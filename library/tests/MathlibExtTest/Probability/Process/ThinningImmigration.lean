/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.ThinningImmigration
import MathlibExt.Probability.Distributions.PoissonKernel

open MeasureTheory ProbabilityTheory
open scoped NNReal unitInterval

-- Even without a finite-mean hypothesis a half-survival transition with immigrant mean 3
-- determines its invariant law, including every singleton probability.
example (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h : thinPoissonImmigration ⟨1 / 2, by norm_num, by norm_num⟩ 3 μ = μ) (n : ℕ) :
    μ.real {n} = Real.exp (-6) * 6 ^ n / n.factorial := by
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hr : unitInterval.toNNReal p * 6 + 3 = 6 := by apply NNReal.eq; norm_num [p]
  rw [(thinPoissonImmigration_fixed_iff p 3 6 μ (by norm_num [p]) hr).1 h,
    poissonMeasure_real_singleton]
  norm_num

-- No survivors and no immigrants give the empty count, even from a positive Poisson input.
example : thinPoissonImmigration 0 0 (poissonMeasure 7) = Measure.dirac 0 := by
  simp [thinPoissonImmigration_poissonMeasure, poissonMeasure_zero]
