/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne
import Mathlib.Tactic.NormNum

/-!
# Tests for the three-dissection of the quotient of the fourth and first Euler products

The identity is applied at `q = 1/2` and `q = I/2`, with their nonzero quadratic coefficients
simplified, and at `q = 0`.

## References

- Robson da Silva, *Extending Congruences for the Number of Smallest Parts in Overpartitions with
  Smallest Part Even*, INTEGERS 26 (2026), Article A62, Lemma 2.
-/

namespace MathlibExtTest.NumberTheory
namespace OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne

open MetaMathlibExt QPochhammer

example :
    let q : ℂ := 1 / 2
    let f (k : ℕ) := qPochhammerInfRaw (q ^ k) (q ^ k)
    f 4 / f 1 = f 12 * f 18 ^ 4 / (f 3 ^ 3 * f 36 ^ 2) +
      q * f 6 ^ 2 * f 9 ^ 3 * f 36 / (f 3 ^ 4 * f 18 ^ 2) +
      (1 / 2 : ℂ) * f 6 * f 18 * f 36 / f 3 ^ 3 := by
  intro q f
  have hq : ‖q‖ < 1 := by norm_num [q, norm_div]
  have h₂ : 2 * q ^ 2 = (1 / 2 : ℂ) := by norm_num [q]
  simpa only [f, pow_one, h₂, mul_div_assoc, mul_assoc] using
    qPochhammer_three_dissection_ratio_four_one q hq

example :
    let q : ℂ := Complex.I / 2
    let f (k : ℕ) := qPochhammerInfRaw (q ^ k) (q ^ k)
    f 4 / f 1 = f 12 * f 18 ^ 4 / (f 3 ^ 3 * f 36 ^ 2) +
      q * f 6 ^ 2 * f 9 ^ 3 * f 36 / (f 3 ^ 4 * f 18 ^ 2) -
      (1 / 2 : ℂ) * f 6 * f 18 * f 36 / f 3 ^ 3 := by
  intro q f
  have hq : ‖q‖ < 1 := by norm_num [q, norm_div]
  have h₂ : 2 * q ^ 2 = -(1 / 2 : ℂ) := by norm_num [q, div_pow]
  simpa only [f, pow_one, h₂, neg_mul, neg_div, sub_eq_add_neg,
    mul_div_assoc, mul_assoc] using qPochhammer_three_dissection_ratio_four_one q hq

example : qPochhammerInfRaw ((0 : ℂ) ^ 4) ((0 : ℂ) ^ 4) / qPochhammerInfRaw 0 0 = 1 := by
  convert qPochhammer_three_dissection_ratio_four_one 0 (by simp) using 1
  norm_num [qPochhammerInfRaw_eq_tprod]

end OverpartitionSpt2CongruencesQPochhammerThreeDissectionRatioFourOne
end MathlibExtTest.NumberTheory
