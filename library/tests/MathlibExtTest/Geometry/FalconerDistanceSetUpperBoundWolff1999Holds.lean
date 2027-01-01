/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FalconerDistanceSetLowerBound
import MathlibExt.Geometry.FalconerDistanceSetUpperBoundWolff1999Holds

/-!
# Tests for Wolff's planar distance threshold bound

The bound for the threshold as a real number, the comparison with the bound `3 / 2`, the interval
that it leaves together with the lower bound `1`, and the threshold property at `4 / 3` recovered
from it.
-/

open scoped ENNReal

namespace MathlibExtTest.Geometry.FalconerDistanceSetUpperBoundWolff1999Holds

/-- As a real number, the planar distance threshold is at most `4 / 3`. -/
example : FalconerDistanceSet.planarDistanceThreshold.toReal ≤ 4 / 3 := by
  simpa using ENNReal.toReal_mono (by finiteness)
    FalconerDistanceSetWanted.upperBound_Wolff1999_holds

/-- The planar distance threshold is strictly below `3 / 2`, the bound of Falconer's theorem. -/
example : FalconerDistanceSet.planarDistanceThreshold < 3 / 2 := by
  refine FalconerDistanceSetWanted.upperBound_Wolff1999_holds.trans_lt ?_
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

/-- The planar distance threshold lies between `1` and `4 / 3`. -/
example : FalconerDistanceSet.planarDistanceThreshold ∈ Set.Icc 1 (4 / 3) :=
  ⟨FalconerDistanceSetWanted.lowerBound_Falconer1985_holds,
    FalconerDistanceSetWanted.upperBound_Wolff1999_holds⟩

/-- The infimum is attained, so the bound gives back the threshold property at `4 / 3`. -/
example : FalconerDistanceSet.planarThresholdProperty (4 / 3) :=
  FalconerDistanceSet.planarThresholdProperty_mono
    FalconerDistanceSet.planarThresholdProperty_planarDistanceThreshold
    FalconerDistanceSetWanted.upperBound_Wolff1999_holds

end MathlibExtTest.Geometry.FalconerDistanceSetUpperBoundWolff1999Holds
