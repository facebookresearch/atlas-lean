/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RenyiOrderMonotone
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Tests for the monotonicity of the Rényi divergence in its order

* Probability mass functions, through their measures.
* Real Gaussians with a common variance: the divergence at order `2` is at most that at order `3`,
  as the closed form `α (m - n)² / (2 v)` also shows.
* The order `1` cannot be included: by the convention of `renyiDiv` the divergence of a
  probability measure from itself is `⊤` at order `1` and `0` at order `2`.
-/

namespace MathlibExtTest.InformationTheory.RenyiOrderMonotone

open MeasureTheory ProbabilityTheory MathlibExt.InformationTheory.RenyiDivergence
open scoped NNReal

-- Probability mass functions on a measurable space with measurable singletons.
example {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] (p q : PMF X) {α β : ℝ}
    (hα : 1 < α) (hαβ : α ≤ β) :
    renyiDiv p.toMeasure q.toMeasure α ≤ renyiDiv p.toMeasure q.toMeasure β :=
  renyiDiv_le_renyiDiv_of_order_le _ _ hα hαβ

-- Real Gaussians with a common nonzero variance: orders `2` and `3`, and the closed forms.
example (m n : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    renyiDiv (gaussianReal m v) (gaussianReal n v) 2 ≤
        renyiDiv (gaussianReal m v) (gaussianReal n v) 3 ∧
      ((2 * (m - n) ^ 2 / (2 * v) : ℝ) : EReal) ≤ ((3 * (m - n) ^ 2 / (2 * v) : ℝ) : EReal) := by
  have h := renyiDiv_le_renyiDiv_of_order_le (gaussianReal m v) (gaussianReal n v)
    (α := 2) (β := 3) (by norm_num) (by norm_num)
  refine ⟨h, ?_⟩
  rwa [renyiDiv_gaussianReal m n hv (by norm_num), renyiDiv_gaussianReal m n hv (by norm_num)]
    at h

-- The order `1` is excluded: `⊤` at order `1` (a convention) against `0` at order `2`.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ¬ renyiDiv μ μ 1 ≤ renyiDiv μ μ 2 := by
  rw [renyiDiv_of_le_one le_rfl, renyiDiv_self μ (by norm_num : (1 : ℝ) < 2)]
  exact not_le.2 EReal.zero_lt_top

end MathlibExtTest.InformationTheory.RenyiOrderMonotone
