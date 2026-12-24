/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.FourCornerDiscrepancy

/-! # Tests for normalized rectangle discrepancy and the four-corner expectation -/

open MathlibExt.Computability.CommunicationComplexity.Discrepancy Finset
open scoped BigOperators

namespace MathlibExtTest.FourCornerDiscrepancy

-- AND on two single bits has signed rows (+,+) and (+,-). Its squared row correlations
-- contribute one on the diagonal and zero off it, so their mean is 1/2 rather than zero or one.
private def andSign (x y : Fin 2) := bitSign (decide (x = 1 ∧ y = 1))

example : fourCornerMoment andSign = 1 / 2 := by
  norm_num [fourCornerMoment_eq_expect_sq, expect_eq_sum_div_card, Fin.sum_univ_two, andSign,
    bitSign]

-- The singleton in its negative corner has absolute mass 1/4, not one: the denominator is
-- the size of the entire 2-by-2 input space. An empty rectangle has mass zero.
example : uniformDiscrepancy (fun x y : Fin 2 => decide (x = 1 ∧ y = 1)) ({1} ×ˢ {1}) = 1 / 4 := by
  norm_num [uniformDiscrepancy, bitSign, Fintype.card_prod]

example {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Y → Bool) (B : Finset Y) :
    uniformDiscrepancy g (∅ ×ˢ B) = 0 := by simp [uniformDiscrepancy]

-- All-negative entries attain the bound on the full rectangle, even for unequal dimensions.
example : uniformDiscrepancy (fun (_ : Fin 2) (_ : Fin 3) => true) (univ ×ˢ univ) = 1 ∧
    fourCornerMoment (fun (_ : Fin 2) (_ : Fin 3) => bitSign true) = 1 := by
  norm_num [fourCornerMoment, uniformDiscrepancy, bitSign, Fintype.card_prod, expect_const]

-- The source's bit-string theorem applies to the maximum, not just a chosen rectangle.
example (n : ℕ) (g : Bits n → Bits n → Bool) :
    univ.sup' univ_nonempty (fun R : Finset (Bits n) × Finset (Bits n) =>
      uniformDiscrepancy g (R.1 ×ˢ R.2)) ≤ fourCornerMoment (fun x y => bitSign (g x y)) ^
        (1 / 4 : ℝ) := max_discrepancy_bits_le_fourCornerMoment_rpow n g

end MathlibExtTest.FourCornerDiscrepancy
