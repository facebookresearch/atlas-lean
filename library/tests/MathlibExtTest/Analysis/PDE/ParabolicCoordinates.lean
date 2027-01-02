/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.ParabolicCoordinates

/-!
# Tests for confocal parabolic coordinates in the plane

* Values of the parabolic coordinate map at sample parameters.
* The map takes the same value at `(σ, τ)` and `(-σ, -τ)`.
* On the level curve `τ = 1`, the point with `σ = 2` is at distance `5 / 2` from the focus and from
  the directrix `y = -1`.
-/

open MathlibExt.Analysis.PDE

example : parabolicCoordinateMap (1, 1) 0 = 1 ∧ parabolicCoordinateMap (1, 1) 1 = 0 := by
  norm_num

example : parabolicCoordinateMap (2, 0) 0 = 0 ∧ parabolicCoordinateMap (2, 0) 1 = 2 := by
  norm_num

example (σ τ : ℝ) : parabolicCoordinateMap (-σ, -τ) = parabolicCoordinateMap (σ, τ) := by
  ext i
  fin_cases i <;> simp

example : dist (parabolicCoordinateMap (2, 1)) 0 = 5 / 2 := by
  rw [dist_parabolicCoordinateMap_zero]
  norm_num

example : |parabolicCoordinateMap (2, 1) 1 - -1| = dist (parabolicCoordinateMap (2, 1)) 0 := by
  simpa using abs_parabolicCoordinateMap_one_add_sq_right 2 1
