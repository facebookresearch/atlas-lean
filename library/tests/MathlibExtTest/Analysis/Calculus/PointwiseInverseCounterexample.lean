/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.PointwiseInverseCounterexample

open PointwiseInverseExample Metric Set

-- The second coordinate is unchanged all along the exceptional axis.
example : oscillatingMap (0,-3) = (0,-3) := by norm_num [oscillatingMap]

-- At a non-origin axis point the x-direction is scaled by one half, but y is untouched.
example : fderiv ℝ oscillatingMap (0,-3) (2,5) = (1,5) := by
  obtain ⟨e, he, h⟩ := differentiable_and_invertible_on_axis.2 (-3)
  rw [he.fderiv]; convert h 2 5 using 1 <;> norm_num

-- Extract a pair of distinct points with equal images in a prescribed, small ball.
example : ∃ u ∈ ball ((0,0) : ℝ × ℝ) (1/100), ∃ v ∈ ball ((0,0) : ℝ × ℝ) (1/100),
    oscillatingMap u = oscillatingMap v ∧ u ≠ v := by
  have H := not_injOn_nhds_axis 0 (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds
    (x := ((0,0) : ℝ × ℝ)) (show (0 : ℝ) < 1/100 by norm_num)))
  simpa only [InjOn, not_forall, exists_prop] using H

-- The obstruction is local at nonzero heights too, and rules out global C¹ regularity.
example (h : ContDiffAt ℝ 1 oscillatingMap (0,7)) : False := not_contDiffAt_axis 7 h
example : ¬ContDiff ℝ 1 oscillatingMap := fun h => not_contDiffAt_axis 0 h.contDiffAt
