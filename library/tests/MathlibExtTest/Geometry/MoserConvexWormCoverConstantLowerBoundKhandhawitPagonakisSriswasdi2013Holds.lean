/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MoserConvexWormCoverConstantLowerBoundKhandhawitPagonakisSriswasdi2013Holds

/-!
# Tests for the Khandhawit–Pagonakis–Sriswasdi lower bound
-/

namespace MoserConvexWormCoverConstant

example :
    23 / 100 < convexWormCoverConstant := by
  exact (by norm_num : (23 : ℝ) / 100 < 232239 / 1000000).trans_le
    lowerBoundKhandhawitPagonakisSriswasdi2013_holds

example (U : Set ℂ) (hU : IsConvexUniversalCover U) :
    MeasureTheory.volume U ≠ ENNReal.ofReal (23 / 100) := by
  intro h
  have hu := convexUpperBound_of_cover
    (by norm_num : (0 : ℝ) ≤ 23 / 100) ⟨U, hU, h.le⟩
  have hl : (232239 : ℝ) / 1000000 ≤ convexWormCoverConstant :=
    lowerBoundKhandhawitPagonakisSriswasdi2013_holds
  linarith

end MoserConvexWormCoverConstant
