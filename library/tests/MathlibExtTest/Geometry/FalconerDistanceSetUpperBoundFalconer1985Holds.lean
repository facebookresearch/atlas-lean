/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FalconerDistanceSetUpperBoundFalconer1985Holds

/-!
# A closed disk and Falconer's planar distance threshold bound
-/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Geometry.FalconerDistanceSetUpperBoundFalconer1985Holds

example :
    0 < volume (FalconerDistanceSet.distanceSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
      1)) := by
  have hdim : dimH (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = 2 := by
    simpa using Real.dimH_of_mem_nhds
      (Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one)
  apply FalconerDistanceSet.planarThresholdProperty_planarDistanceThreshold _
    (isCompact_closedBall _ _)
  refine lt_of_le_of_lt FalconerDistanceSetWanted.upperBound_Falconer1985_holds ?_
  rw [hdim, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end MathlibExtTest.Geometry.FalconerDistanceSetUpperBoundFalconer1985Holds
