/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.FalconerDistanceSetWolff1999PlanarSufficiencyHolds

/-!
# Tests for Wolff's planar distance set theorem

A solid disc, a set of the critical dimension of the 1985 bound, the contrapositive for null
distance sets, and the resulting bound on the planar distance threshold.
-/

open MeasureTheory
open scoped ENNReal

namespace MathlibExtTest.Geometry.FalconerDistanceSetWolff1999PlanarSufficiencyHolds

/-- The unit disc has dimension two, so its distance set has positive length. -/
example : 0 < volume (FalconerDistanceSet.distanceSet
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  refine FalconerDistanceSetWanted.wolff1999PlanarSufficiency_holds _ (isCompact_closedBall 0 1) ?_
  have h : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
  rw [Real.dimH_of_nonempty_interior h, finrank_euclideanSpace_fin]
  refine (ENNReal.div_lt_iff (by simp) (by simp)).mpr ?_
  norm_num

/-- Dimension exactly `3 / 2` is allowed here, although the strict bound `3 / 2 < dimH E` of
Falconer's theorem fails for it. -/
example {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E) (hdim : dimH E = 3 / 2) :
    0 < volume (FalconerDistanceSet.distanceSet E) := by
  refine FalconerDistanceSetWanted.wolff1999PlanarSufficiency_holds E hE ?_
  rw [hdim, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

/-- A compact planar set whose distance set is null has dimension at most `4 / 3`. -/
example {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : IsCompact E)
    (h : volume (FalconerDistanceSet.distanceSet E) = 0) : dimH E ≤ 4 / 3 := by
  by_contra! hdim
  exact (FalconerDistanceSetWanted.wolff1999PlanarSufficiency_holds E hE hdim).ne' h

/-- The planar distance threshold is at most `4 / 3`. -/
example : FalconerDistanceSet.planarDistanceThreshold ≤ 4 / 3 := by
  refine FalconerDistanceSet.planarDistanceThreshold_le_of_admissible ⟨⟨zero_le, ?_⟩,
    FalconerDistanceSetWanted.wolff1999PlanarSufficiency_holds⟩
  refine ENNReal.div_le_of_le_mul ?_
  norm_num

end MathlibExtTest.Geometry.FalconerDistanceSetWolff1999PlanarSufficiencyHolds
