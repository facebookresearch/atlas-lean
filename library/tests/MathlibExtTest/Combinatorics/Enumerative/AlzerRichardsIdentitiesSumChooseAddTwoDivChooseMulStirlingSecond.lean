/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AlzerRichardsIdentitiesSumChooseAddTwoDivChooseMulStirlingSecond
import Mathlib.Tactic.NormNum

/-!
# Tests for alternating Stirling sums with `binom{n+1}{k+2}`

Concrete instances of the two Alzer–Richards identities with non-trivial
Bernoulli values and denominators greater than one.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AlzerRichardsIdentitiesSumChooseAddTwoDivChooseMulStirlingSecond

open Finset MetaMathlibExt

-- With n = 3 and r = 2 both non-zero summands contribute and the Bernoulli
-- values B_1 = -1/2 and B_2 = 1/6 appear.
example :
    ∑ k ∈ range 3, (-1 : ℚ) ^ k *
        ((Nat.choose 4 (k + 2) : ℚ) / ((2 + k).choose k : ℚ)) *
          (Nat.stirlingSecond (2 + k) k : ℚ) = -1 / 6 := by
  have h := (sum_choose_add_two_div_choose_mul_stirlingSecond (n := 3) (by decide)).1
    2 (by decide) (by decide)
  rw [show (2 : ℕ) - 1 = 1 by decide, bernoulli_one, bernoulli_two] at h
  norm_num at h ⊢
  exact h

-- With n = 3 the second identity uses B_3 = 0 and B_4 = -1/30 together with
-- the (-1/2)^4 * 4! correction.
example :
    ∑ k ∈ range 3, (-1 : ℚ) ^ k *
        ((Nat.choose 4 (k + 2) : ℚ) / ((4 + k).choose k : ℚ)) *
          (Nat.stirlingSecond (4 + k) k : ℚ) = 19 / 15 := by
  have h := (sum_choose_add_two_div_choose_mul_stirlingSecond (n := 3) (by decide)).2
  have hB3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hB4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four] <;> norm_num
  simp only [hB3, hB4] at h
  norm_num [Nat.factorial] at h ⊢
  linarith

end MathlibExtTest.Combinatorics.Enumerative.AlzerRichardsIdentitiesSumChooseAddTwoDivChooseMulStirlingSecond
