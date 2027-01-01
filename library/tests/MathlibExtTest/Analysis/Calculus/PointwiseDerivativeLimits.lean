/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PointwiseDerivativeLimits

open Real Filter Set Topology

example : rationalPeak 0 0 = 1 ∧ rationalPeak 0 1 = 1 / 2 := by norm_num [rationalPeak]

example : deriv (rationalPeak 0) 1 = -(1 / 2) := by
  rw [(hasDerivAt_rationalPeak 0 1).deriv]
  norm_num

example : Tendsto (fun n => rationalPeak n 1) atTop (𝓝 0) ∧
    Tendsto (fun n => deriv (rationalPeak n) 0) atTop (𝓝 0) := by
  exact ⟨by simpa using rationalPeak_pointwise_counterexample.1 1,
    rationalPeak_pointwise_counterexample.2.2.1 0⟩

-- Right-sided intervals are enough to witness nonuniformity.
example : ¬ TendstoUniformlyOn (fun n => deriv (rationalPeak n)) (fun _ => 0) atTop
    (Icc (0 : ℝ) 1) :=
  rationalPeak_pointwise_counterexample.2.2.2 _ inferInstance (subset_closure (by simp))
    ⟨1, by simp, one_ne_zero⟩

example : ¬ DifferentiableAt ℝ (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) 0 :=
  fun h => rationalPeak_pointwise_counterexample.2.1 h.continuousAt
