/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Decision.ExpectedImprovement
import Mathlib.Tactic.NormNum

/-!
# Tests for the expected improvement of a last test

* The two options of the example with `ε = 1/10` and `M = 9`: the first improves surely, by `1`;
  the second improves with probability `1/10`, by `90` whenever it improves, and has the expected
  improvement `9`.
* An option that is surely worse than the best value so far has expected improvement `0`, and a
  test of it is not worth any positive price.
* A sure value equal to the mean of an option never has a larger expected improvement.
* Normal values with the same mean and the variances `1` and `4`: the second has the strictly
  larger expected improvement.

The concrete examples prove their numerical assumptions; the general tests take the probability
space, the integrability and the sign of the price as hypotheses.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Decision.ExpectedImprovement
open scoped NNReal

namespace MathlibExtTest.Probability.Decision.ExpectedImprovement

/-- **The example with $\varepsilon = 1/10$ and $M = 9$.** With the best value $b$ so far, the
option of value $b + 1$ improves with probability $1$ and expected improvement $1$, and the option
of value $b + 90$ with probability $1/10$ and $b$ otherwise improves with probability $1/10$ and
expected improvement $9$. -/
theorem one_tenth_and_nine (b : ℝ) :
    (coin (1 / 10)).real {ω | b < (fun _ : Bool => b + 1) ω} = 1 ∧
      (coin (1 / 10)).real {ω | b < if ω then b + 9 / (1 / 10) else b} = 1 / 10 ∧
      expectedImprovement (coin (1 / 10)) (fun _ => b + 1) b = 1 ∧
      expectedImprovement (coin (1 / 10)) (fun ω => if ω then b + 9 / (1 / 10) else b) b = 9 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := probability_of_improvement_misleads b (ε := 1 / 10) (M := 9)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3, h4⟩

/-- **An option that is surely worse.** On a probability space, an option whose value is $b - 1$,
below the best value $b$ so far, has expected improvement $0$, and for every price $c > 0$ its
test is not worth the price. -/
theorem surely_worse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b c : ℝ) (hc : 0 < c) :
    expectedImprovement μ (fun _ => b - 1) b = 0 ∧
      ¬ b < ∫ ω, max b ((fun _ : Ω => b - 1) ω) ∂μ - c := by
  have h0 : expectedImprovement μ (fun _ => b - 1) b = 0 := by
    simp [expectedImprovement]
  refine ⟨h0, fun h => ?_⟩
  have := ((last_test (μ := μ) (integrable_const (b - 1)) (integrable_const (b - 1)) b
    c).2.2.2.2).1 h
  linarith

/-- **A sure value at the mean.** On a probability space, for an integrable option $X$ and every
best value $b$ so far, the sure value $E X$ has an expected improvement at most that of $X$. -/
theorem sure_value_at_the_mean {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (b : ℝ) :
    expectedImprovement μ (fun _ => ∫ ω, X ω ∂μ) b ≤ expectedImprovement μ X b :=
  spread_raises_improvement bot_le hX (by rw [condExp_bot]) b

/-- **Normal values with the same mean.** For a normal value with mean $m$, the variance $4$ gives
a strictly larger expected improvement over every best value $b$ than the variance $1$. -/
theorem normal_one_and_four (m b : ℝ) :
    expectedImprovement (gaussianReal m 1) id b < expectedImprovement (gaussianReal m 4) id b :=
  normal_spread m b one_pos (by norm_num)

end MathlibExtTest.Probability.Decision.ExpectedImprovement
