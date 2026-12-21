/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianThresholdRateMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real Set

example (t : ℝ) (ht : 0 < t) (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 1) (ne : r ≠ 0) :
    (gaussianReal 0 1).real {z : ℝ | t < r*0+sqrt (1-r^2)*z} <
      1-cdf (gaussianReal 0 1) (sqrt (t^2-(0:ℝ)^2)) := by
  have h := (gaussian_threshold_rate_maximum t 0 ht (by simpa using ht)).2.2 r hr
  exact lt_of_le_of_ne h.1 (fun e => ne (by simpa using h.2.mp e))
