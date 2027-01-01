/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GroupRelativeImprovement

/-!
# Tests for the unclipped GRPO objective and the gain in expected reward

* A policy compared with itself as sampling policy has unclipped objective $0$.
* Since total variation distances are at most $1$, the gain in expected reward is at least
  $L_x - 2(1 - s_x)/s_x - 2$.

Both examples assume probability measures, a measurable reward with values in $[0, 1]$ and
$\varepsilon > 0$; the second also assumes $\pi_x \ll \alpha_x$, $\varepsilon \le 3/4$ and
$(1 - s_x)/s_x \ge 0$.
-/

namespace CSLibExtTest.MachineLearning.GroupRelativeImprovement

open MeasureTheory Cslib.MachineLearning.GroupRelativeImprovement
open Cslib.MachineLearning.GroupRelativeAdvantage (normalizer)
open MathlibExt.Probability.TotalVariationDistance (totalVariationDist_le_one)

variable {X Y : Type*} [MeasurableSpace Y]

/-- A policy compared with itself as sampling policy has unclipped objective $0$. -/
example {α : X → Measure Y} {r : X → Y → ℝ} {ε : ℝ} {x : X} [IsProbabilityMeasure (α x)]
    (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) :
    unclippedObjective α α r ε x = 0 := by
  have h := unclippedObjective_sub (π := α) (α := α) (πk := α) (Measure.AbsolutelyContinuous.refl _)
    hr hr01 hε
  simpa using h

/-- Since total variation distances are at most $1$, the gain in expected reward is at least
$L_x - 2(1 - s_x)/s_x - 2$. -/
example {π πk α : X → Measure Y} {r : X → Y → ℝ} {ε : ℝ} {x : X} [IsProbabilityMeasure (π x)]
    [IsProbabilityMeasure (πk x)] [IsProbabilityMeasure (α x)] (hπα : π x ≪ α x)
    (hr : Measurable (r x)) (hr01 : ∀ y, r x y ∈ Set.Icc (0 : ℝ) 1) (hε0 : 0 < ε)
    (hε1 : ε ≤ 3 / 4) (hc : 0 ≤ (1 - normalizer α r ε x) / normalizer α r ε x) :
    unclippedObjective π α r ε x - 2 * ((1 - normalizer α r ε x) / normalizer α r ε x) - 2 ≤
      expectedReward π r x - expectedReward πk r x := by
  have h := le_sub_expectedReward (πk := πk) hπα hr hr01 hε0 hε1
  have hD := totalVariationDist_le_one (μ := π x) (ν := α x)
  have hC := totalVariationDist_le_one (μ := πk x) (ν := α x)
  nlinarith

end CSLibExtTest.MachineLearning.GroupRelativeImprovement
