/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.PoissonFactorialMoments

/-! # Factorial moments of the Poisson law: examples

The identity map of `ℝ` under the Poisson law of mean $2$ has mean $2$ and second factorial moment
$4$, and the zeroth factorial moment of any Poisson variable is $1$. -/

namespace MathlibExtTest.Probability.PoissonFactorialMoments

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability
open scoped NNReal

example : ∫ x, x ∂(PoissonWeakConvergence.poissonProbMeasure 2 : Measure ℝ) = 2 := by
  have h := (poisson_factorial_moments
    (HasLaw.id (μ := (PoissonWeakConvergence.poissonProbMeasure 2 : Measure ℝ))) 1).2
  simpa using h

example : ∫ x, x * (x - 1) ∂(PoissonWeakConvergence.poissonProbMeasure 2 : Measure ℝ) = 4 := by
  have h := (poisson_factorial_moments
    (HasLaw.id (μ := (PoissonWeakConvergence.poissonProbMeasure 2 : Measure ℝ))) 2).2
  norm_num [prod_range_succ] at h
  exact h

example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ℝ} {lam : ℝ≥0}
    (hZ : HasLaw Z (PoissonWeakConvergence.poissonProbMeasure lam : Measure ℝ) P) :
    ∫ ω, ∏ i ∈ range 0, (Z ω - i) ∂P = 1 := by
  simpa using (poisson_factorial_moments hZ 0).2

end MathlibExtTest.Probability.PoissonFactorialMoments
