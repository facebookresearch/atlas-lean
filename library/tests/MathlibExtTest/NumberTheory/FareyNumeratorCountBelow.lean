/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyNumeratorFormula

open MathlibExt.NumberTheory.FareyNumeratorWanted

-- In F₅ the fractions 1/5, 1/4 and 1/3 count, but 1/2 itself does not.
example : fareyNumeratorCountBelow 5 1 (1 / 2) = 3 :=
  fareyNumeratorCountBelow_five_one_half

example : (5 : ℚ) * Nat.totient 1 / 1 - (2 : ℚ) * Nat.totient 1 -
    ∑ d ∈ Nat.divisors 1, (ArithmeticFunction.moebius d : ℚ) * ((5 % d : ℕ) / (d : ℚ)) = 3 := by
  decide +kernel

-- With numerator 2, only 2/5 is below 1/2. The divisor 2 contributes −1/2 to the sum.
private theorem formula_five_two_two :
    (5 : ℚ) * Nat.totient 2 / 2 - (2 : ℚ) * Nat.totient 2 -
    ∑ d ∈ Nat.divisors 2, (ArithmeticFunction.moebius d : ℚ) * ((5 % d : ℕ) / (d : ℚ)) = 1 := by
  decide +kernel

example : (fareyNumeratorCountBelow 5 2 (1 / 2) : ℚ) = 1 :=
  (fareyNumeratorCountBelow_inv_formula 2 5 2 (by decide) (by decide) (by decide) (by decide)).trans
    formula_five_two_two

-- The denominator 2 is coprime to 1, so a weak cutoff would give 4 instead of 3.
example : (fareyNumeratorCountBelow 5 1 (1 / 2) : ℚ) = 3 :=
  (fareyNumeratorCountBelow_inv_formula 1 5 2 (by decide) (by decide) (by decide) (by decide)).trans
    (by decide +kernel)
