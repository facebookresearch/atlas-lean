/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.MotionIncidences.DistanceEnergy

/-! # The uniform energy estimate at general `ε > 0` and at `ε = 1/2` (power `7/2`). -/

namespace MathlibExt.Geometry.DistanceMultiplicityEnergyErdosProblem95Wanted

example (ε : ℝ) (h : 0 < ε) :
    ∃ C : ℝ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      ∑ u ∈ distanceSet A, (distanceMultiplicity A u : ℝ) ^ 2 ≤ C * (A.card : ℝ) ^ (3 + ε) :=
  distanceEnergyBound_holds ε h

example :
    ∃ C : ℝ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      ∑ u ∈ distanceSet A, (distanceMultiplicity A u : ℝ) ^ 2 ≤ C * (A.card : ℝ) ^ (7 / 2 : ℝ) := by
  have h := distanceEnergyBound_holds (1 / 2) (by norm_num)
  norm_num at h ⊢
  exact h

end MathlibExt.Geometry.DistanceMultiplicityEnergyErdosProblem95Wanted
