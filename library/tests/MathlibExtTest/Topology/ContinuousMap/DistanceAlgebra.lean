/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.ContinuousMap.DistanceAlgebra
import Mathlib.Topology.UnitInterval

open Set ContinuousMap unitInterval

-- At the center the distance vanishes, but at a different point it need not.
example : distanceFrom (0 : ℝ) 0 = 0 ∧ distanceFrom (0 : ℝ) (-3) = 3 := by
  norm_num [distanceFrom, Real.dist_eq]

-- Start with just the distances on the unit interval; constants are not adjoined by hand.
example : (1 : C(I, ℝ)) ∈ closure
    ((NonUnitalAlgebra.adjoin ℝ (range (distanceFrom (X := I)))) : Set C(I, ℝ)) := by
  apply dense_of_distanceFrom_mem_closure (NonUnitalAlgebra.adjoin ℝ (range (distanceFrom (X := I))))
  exact fun p => subset_closure (NonUnitalAlgebra.subset_adjoin ℝ (mem_range_self p))

example : distanceFrom () ∈ (⊥ : NonUnitalSubalgebra ℝ C(Unit, ℝ)) :=
  (singleton_distance_algebra_obstruction (X := Unit)).1 ()

-- The singleton example satisfies the distance condition, yet even one cannot be approximated.
example : ¬ Dense ((⊥ : NonUnitalSubalgebra ℝ C(Unit, ℝ)) : Set C(Unit, ℝ)) :=
  fun h => (singleton_distance_algebra_obstruction (X := Unit)).2 (h 1)
