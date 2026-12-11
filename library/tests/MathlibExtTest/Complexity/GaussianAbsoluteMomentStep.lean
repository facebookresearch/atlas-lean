/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianAbsoluteMomentStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real

example (v : NNReal) (hv : v ≠ 0) :
    (∫ x : ℝ, |x|^(3:ℝ) ∂gaussianReal 0 v) =
      2*(v:ℝ)*(∫ x : ℝ, |x|^(1:ℝ) ∂gaussianReal 0 v) := by
  have h := (gaussian_absolute_moment_step v hv 1 (by norm_num)).2.2
  norm_num at h ⊢; linarith
