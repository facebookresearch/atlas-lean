/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LebesgueUniversalCoveringConstantElekes1994DiskTriangleLowerBoundHolds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Tests for Elekes's disk-and-triangle lower bound -/

namespace MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantElekes1994DiskTriangleLowerBoundHolds

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

-- The statement, unfolded.
example : ENNReal.ofReal 0.8257 ≤ lebesgueUniversalCoveringConstant :=
  elekes1994DiskTriangleLowerBound_holds

-- Every universal convex cover has area at least `0.8257`.
example (Ω : Set Plane) (hΩ : IsUniversalConvexCover Ω) :
    ENNReal.ofReal 0.8257 ≤ planarArea Ω :=
  elekes1994DiskTriangleLowerBound_holds.trans (sInf_le ⟨Ω, hΩ, rfl⟩)

-- The bound strictly improves the disk lower bound `π/4`.
example : ENNReal.ofReal (Real.pi / 4) < lebesgueUniversalCoveringConstant := by
  refine lt_of_lt_of_le ?_ elekes1994DiskTriangleLowerBound_holds
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  linarith [Real.pi_lt_d2]

-- Together with Pál's hexagon bound, the constant lies between `0.8257` and `√3/2`.
example : ENNReal.ofReal 0.8257 ≤ lebesgueUniversalCoveringConstant ∧
    lebesgueUniversalCoveringConstant ≤ ENNReal.ofReal (Real.sqrt 3 / 2) :=
  ⟨elekes1994DiskTriangleLowerBound_holds, pal1920HexagonUpperBound_holds⟩

-- The constant is positive.
example : 0 < lebesgueUniversalCoveringConstant :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) elekes1994DiskTriangleLowerBound_holds

-- A minimal universal convex cover has area at least `0.8257`.
example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧ ENNReal.ofReal 0.8257 ≤ planarArea Ω := by
  obtain ⟨Ω, hΩ, harea⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, hΩ, harea ▸ elekes1994DiskTriangleLowerBound_holds⟩

-- No convex set of area less than `0.8257`, such as the closed disk of radius `1/2` (of area
-- `π/4`), is a universal convex cover.
example : ¬ IsUniversalConvexCover (Metric.closedBall (0 : Plane) (1 / 2)) := by
  intro h
  have h1 := elekes1994DiskTriangleLowerBound_holds.trans (sInf_le ⟨_, h, rfl⟩)
  rw [planarArea, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith [Real.pi_lt_d2]

end MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantElekes1994DiskTriangleLowerBoundHolds
