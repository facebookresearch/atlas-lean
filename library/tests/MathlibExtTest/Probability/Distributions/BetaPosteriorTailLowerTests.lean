/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.BetaPosteriorTailLower
import MathlibExt.Probability.Distributions.BetaPosteriorTail

/-!
# Tests for the lower bounds on the tails of an integer-shape Beta posterior

* Item 1 and `main`'s upper bound bracket the upper tail: for `0 < s / m < y < 1`,
  `exp(-m d(s / m, y)) / (m + 1) ≤ P(θ > y) ≤ exp(-m d(s / m, y))`.
* For the uniform law `Beta(1, 1)` and `y = 1 / 2`, both items give probability at least `1 / 4`.
-/

namespace MathlibExtTest.Probability.Distributions.BetaPosteriorTailLower

open MeasureTheory ProbabilityTheory InformationTheory Real Set

-- The two-sided bracket of the upper tail, with `main`'s upper bound.
example (s f : ℕ) {x y : unitInterval} (hx : (x : ℝ) = s / ((s + f + 1 : ℕ) : ℝ))
    (hx0 : 0 < (x : ℝ)) (hxy : (x : ℝ) < y) (hy1 : (y : ℝ) < 1) :
    exp (-((s + f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) /
        (((s + f + 1 : ℕ) : ℝ) + 1) ≤
      (betaMeasure ((s : ℝ) + 1) ((f : ℝ) + 1)).real (Ioi (y : ℝ)) ∧
    (betaMeasure ((s : ℝ) + 1) ((f : ℝ) + 1)).real (Ioi (y : ℝ)) ≤
      exp (-((s + f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) := by
  have hm : (0 : ℝ) < ((s + f + 1 : ℕ) : ℝ) := by positivity
  refine ⟨(betaMeasure_nat_real_tails_ge_exp s f (hx0.trans hxy) hy1).1 x hx,
    betaMeasure_nat_real_Ioi_le_exp_binaryRelativeEntropy s f hx0 hxy hy1 ?_⟩
  rw [hx, mul_div_cancel₀ _ hm.ne']

-- The point `1 / 2` of the unit interval.
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

-- For `Beta(1, 1)`, item 1 with `d(0, 1 / 2) = log 2` gives `P(θ > 1 / 2) ≥ 1 / 4`.
example : 1 / 4 ≤ (betaMeasure ((0 : ℕ) + 1 : ℝ) ((0 : ℕ) + 1 : ℝ)).real (Ioi (1 / 2 : ℝ)) := by
  have h := (betaMeasure_nat_real_tails_ge_exp 0 0 (y := half) (by norm_num [half])
    (by norm_num [half])).1 0 (by simp)
  have hne : half ≠ 1 := fun h => by
    have := congrArg Subtype.val h
    norm_num [half] at this
  have hd := (binaryRelativeEntropy_spec 0 half).2.2.2.2.1
  simp only [hne, ↓reduceIte] at hd
  rw [hd, EReal.toReal_coe] at h
  have hl : log (1 / (1 - (half : ℝ))) = log 2 := by norm_num [half]
  rw [hl, show ((0 + 0 + 1 : ℕ) : ℝ) = 1 by norm_num, neg_mul, one_mul, exp_neg,
    exp_log two_pos] at h
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  rw [hhalf] at h
  exact le_of_eq_of_le (by norm_num) h

-- For `Beta(1, 1)`, item 2 with `d(1, 1 / 2) = log 2` gives `P(θ ≤ 1 / 2) ≥ 1 / 4`.
example : 1 / 4 ≤ (betaMeasure ((0 : ℕ) + 1 : ℝ) ((0 : ℕ) + 1 : ℝ)).real (Iic (1 / 2 : ℝ)) := by
  have h := (betaMeasure_nat_real_tails_ge_exp 0 0 (y := half) (by norm_num [half])
    (by norm_num [half])).2 1 (by simp)
  have hne : half ≠ 0 := fun h => by
    have := congrArg Subtype.val h
    norm_num [half] at this
  have hd := (binaryRelativeEntropy_spec 1 half).2.2.2.2.2.1
  simp only [hne, ↓reduceIte] at hd
  rw [hd, EReal.toReal_coe] at h
  have hl : log (1 / (half : ℝ)) = log 2 := by norm_num [half]
  rw [hl, show ((0 + 0 + 1 : ℕ) : ℝ) = 1 by norm_num, neg_mul, one_mul, exp_neg,
    exp_log two_pos] at h
  have hhalf : (half : ℝ) = 1 / 2 := rfl
  rw [hhalf] at h
  exact le_of_eq_of_le (by norm_num) h

end MathlibExtTest.Probability.Distributions.BetaPosteriorTailLower
