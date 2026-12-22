/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.Geometry.LebesgueUniversalCoveringConstantElekes1994RegularPolygonLowerBoundHolds

/-! # Tests for the regular-polygon lower-bound statement -/

namespace MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantElekes1994RegularPolygonLowerBoundHolds

open MathlibExt.Geometry.LebesgueUniversalCoveringConstantWanted

example : elekes1994RegularPolygonLowerBound ↔
    ∀ Ω : Set Plane, IsUniversalConvexCover Ω → ENNReal.ofReal 0.8271 ≤ planarArea Ω := by
  constructor
  · intro h Ω hΩ
    exact h.trans (sInf_le ⟨Ω, hΩ, rfl⟩)
  · intro h
    refine le_sInf ?_
    rintro _ ⟨Ω, hΩ, rfl⟩
    exact h Ω hΩ

example : ¬ IsUniversalConvexCover (Metric.closedBall (0 : Plane) (1 / 2)) := by
  intro hcover
  have hlower : ENNReal.ofReal 0.8271 ≤ lebesgueUniversalCoveringConstant :=
    elekes1994RegularPolygonLowerBound_holds
  have h := hlower.trans
    (sInf_le (show planarArea (Metric.closedBall (0 : Plane) (1 / 2)) ∈
      admissibleCoverAreas from ⟨_, hcover, rfl⟩))
  have harea : planarArea (Metric.closedBall (0 : Plane) (1 / 2)) =
      ENNReal.ofReal (Real.pi / 4) := by
    rw [planarArea, EuclideanSpace.volume_closedBall_fin_two,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hlt : Real.pi / 4 < 0.8271 := by linarith [Real.pi_lt_d2]
  rw [harea] at h
  exact (not_lt_of_ge h) ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hlt)

example : ∃ Ω : Set Plane, IsUniversalConvexCover Ω ∧
    ENNReal.ofReal 0.8271 ≤ planarArea Ω ∧ planarArea Ω ≤ ENNReal.ofReal 0.844137708398 := by
  obtain ⟨Ω, hΩ, hA⟩ := elekes1994MinimalCoverExists_holds
  exact ⟨Ω, hΩ, hA ▸ elekes1994RegularPolygonLowerBound_holds,
    hA ▸ hansen1992CorrectedBBG2015UpperBound_holds⟩

end MathlibExtTest.Geometry.LebesgueUniversalCoveringConstantElekes1994RegularPolygonLowerBoundHolds
