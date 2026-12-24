/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureLogCurvature
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real ProbabilityTheory

example : ¬ ∀ x : ℝ,deriv (deriv (fun t : ℝ =>
    log ((gaussianPDFReal 2 1 t+gaussianPDFReal (-2) 1 t)/2))) x ≤ 0 := by
  intro h
  have e := (gaussian_mixture_log_curvature 2 1 one_ne_zero).2.2.mp h
  norm_num at e
