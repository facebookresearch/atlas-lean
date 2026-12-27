/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianThresholdFisherMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Real

example : IsGreatest (Set.range (fun t : ℝ =>
    let F := cdf (gaussianReal 0 1)
    (deriv (fun μ => F (t-μ)) 0)^2*(1/F t+1/(1-F t))))
    ((deriv (fun μ : ℝ => cdf (gaussianReal 0 1) (0-μ)) 0)^2*
      (1/cdf (gaussianReal 0 1) 0+1/(1-cdf (gaussianReal 0 1) 0))) := by
  have h := gaussian_threshold_fisher_maximum
  have at0 := h.2.2; dsimp only at at0
  rw [at0]; exact h.2.1
