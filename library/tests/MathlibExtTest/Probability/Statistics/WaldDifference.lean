/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.WaldDifference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open ProbabilityTheory (cdf gaussianReal cdfQuantile_cdf_of_strictMono strictMono_cdf_gaussianReal)
open MeasureTheory Set
open MathlibExt.Probability.Statistics.WaldDifference

-- Unequal sample sizes and unequal proportions distinguish the unpooled formula.
example : variance 4 1 2 1 = 11 / 64 := by
  norm_num [variance, varianceTerm]

-- Equality at both endpoints with a nonzero standard error.
example (α : ℝ) (h : α ∈ Ioo (0 : ℝ) 1) :
    -1 / 4 - critical α * Real.sqrt (11 / 64) ∈ interval 4 1 2 1 α ∧
    -1 / 4 + critical α * Real.sqrt (11 / 64) ∈ interval 4 1 2 1 α := by
  convert endpoints_mem 4 1 2 1 h using 1 <;> norm_num [variance, varianceTerm]

-- A zero standard error does not turn the interval into the empty set.
example : interval 5 5 3 0 (1 / 20) = {1} := by
  have h := (interval_eq_singleton_iff (m := 5) (x := 5) (n := 3) (y := 0)
    (α := 1 / 20) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Set.mem_Ioo])).mpr (by decide)
  norm_num at h
  exact h

-- One extreme sample alone is not enough for collapse.
example : interval 2 1 3 0 (1 / 20) ≠ {1 / 2} := by
  have h := (interval_eq_singleton_iff (m := 2) (x := 1) (n := 3) (y := 0)
    (α := 1 / 20) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [Set.mem_Ioo])).not.mpr (by decide)
  norm_num at h
  exact h

-- Calibrate the error probability to z = 4. The interval is not clipped to [-1,1].
example : (2 : ℝ) ∈ interval 2 1 2 1 (2 * (1 - cdf (gaussianReal 0 1) 4)) := by
  rw [mem_interval_iff, critical, show 1 - 2 * (1 - cdf (gaussianReal 0 1) 4) / 2 =
    cdf (gaussianReal 0 1) 4 by ring,
    cdfQuantile_cdf_of_strictMono _ (strictMono_cdf_gaussianReal 0 one_ne_zero)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [variance, varianceTerm, Real.sqrt_div, h4]
