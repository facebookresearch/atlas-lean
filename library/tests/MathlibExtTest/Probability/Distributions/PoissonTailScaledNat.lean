/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonTailScaledNat

/-! # Tests for fixed-point upper bounds for Poisson tails -/

namespace MathlibExtTest.Probability.Distributions.PoissonTailScaledNat

open ScaledNat
open scoped NNReal

-- `P(K ≥ 5) ≤ 0.004` for `K ~ Poisson(1)` (the exact value is about `0.00366`).
example : (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real (Set.Ici 5) ≤ 4 / 1000 := by
  have h := poissonMeasure_real_Ici_le_toReal_poisTailUb (r := 1) (a := scale) 5
    (by rw [toReal_scale]; norm_num)
  have := (toReal_le_div_iff (u := poisTailUb scale 5) (n := 4) (d := 1000) (by norm_num)).2
    (by decide +kernel)
  push_cast at this
  linarith

-- For `i > 35` only the bound by the first terms of the tail applies:
-- `P(K ≥ 40) ≤ 0.001` for `K ~ Poisson(1)`.
example : (ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).real (Set.Ici 40) ≤ 1 / 1000 := by
  have h := poissonMeasure_real_Ici_le_toReal_poisTailUb (r := 1) (a := scale) 40
    (by rw [toReal_scale]; norm_num)
  have := (toReal_le_div_iff (u := poisTailUb scale 40) (n := 1) (d := 1000) (by norm_num)).2
    (by decide +kernel)
  push_cast at this
  linarith

-- For a mean above `15` likewise: `P(K ≥ 40) ≤ 0.001` for `K ~ Poisson(20)`.
example : (ProbabilityTheory.poissonMeasure (20 : ℝ≥0)).real (Set.Ici 40) ≤ 1 / 1000 := by
  have h20 : toReal (20 * scale) = 20 := by
    unfold toReal; push_cast; field_simp [ne_of_gt cast_scale_pos]
  have h := poissonMeasure_real_Ici_le_toReal_poisTailUb (r := 20) (a := 20 * scale) 40
    (by rw [h20]; norm_num)
  have := (toReal_le_div_iff (u := poisTailUb (20 * scale) 40) (n := 1) (d := 1000)
    (by norm_num)).2 (by decide +kernel)
  push_cast at this
  linarith

-- At `i = 0` the tail is the whole space, and the bound is exactly `1`.
example (a : ℕ) : poisTailUb a 0 = scale := by
  cases a <;> rfl

end MathlibExtTest.Probability.Distributions.PoissonTailScaledNat
