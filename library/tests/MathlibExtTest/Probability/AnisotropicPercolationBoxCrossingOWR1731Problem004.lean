/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import MathlibExt.Probability.AnisotropicPercolationBoxCrossingOWR1731Problem004

/-! # Uniform crossing probabilities in the two anisotropic regimes -/

namespace MathlibExtTest.Probability.AnisotropicBoxCrossing

open MathlibExt.Probability.AnisotropicPercolationBoxCrossingOWR1731Problem004Wanted

-- The constant is chosen before the scale, even in the less likely direction.
example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c ≤ horizontalCrossingProbability (1 / 3) (2 / 3) (3 * n) n := by
  rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num]
  exact anisotropicBoxCrossing_holds (1 / 3) (by norm_num) (by norm_num) 3 (by decide)

-- Aspect ratio one includes the smallest square.
example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c ≤ horizontalCrossingProbability (2 / 3) (1 / 3) n n := by
  simpa only [one_mul, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] using
    anisotropicBoxCrossing_holds (2 / 3) (by norm_num) (by norm_num) 1 (by decide)

end MathlibExtTest.Probability.AnisotropicBoxCrossing
