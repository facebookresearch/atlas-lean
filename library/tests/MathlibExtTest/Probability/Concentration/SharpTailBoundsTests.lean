/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.SharpTailBounds
import Mathlib.Tactic

/-!
# Tests for the attained tail bounds

* A law on $[0, \infty)$ with mean $1$ can put probability $1/2$ at or above $2$, and no more.
* A law with variance $1$ can put probability $1/4$ at distance at least $2$ from its mean, and no
  more.
* A law with variance $1$ can put probability $1/5$ at least $2$ above its mean, and no more.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.Concentration.SharpTailBounds

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Concentration.SharpTailBounds

/-- A law on $[0, \infty)$ with mean $1$ can put probability $1/2$ at or above $2$, and no more. -/
example : IsGreatest {r : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Set.Iio 0) = 0 ∧
    Integrable id ν ∧ ∫ x, x ∂ν = 1 ∧ r = ν.real (Set.Ici 2)} (1 / 2) := by
  have h := markov_isGreatest (a := 2) (m := 1) (by norm_num) (by norm_num)
  rwa [min_eq_right (by norm_num)] at h

/-- A law with variance $1$ can put probability $1/4$ at distance at least $2$ from its mean, and
no more. -/
example : IsGreatest {r : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
    variance id ν = 1 ∧ r = ν.real {x | 2 ≤ |x - ∫ y, y ∂ν|}} (1 / 4) := by
  have h := chebyshev_isGreatest (σ := 1) (c := 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- A law with variance $1$ can put probability $1/5$ at least $2$ above its mean, and no more. -/
example : IsGreatest {r : ℝ | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧
    variance id ν = 1 ∧ r = ν.real {x | 2 ≤ x - ∫ y, y ∂ν}} (1 / 5) := by
  have h := cantelli_isGreatest (σ := 1) (t := 2) (by norm_num)
  norm_num at h
  exact h

end MathlibExtTest.Probability.Concentration.SharpTailBounds
