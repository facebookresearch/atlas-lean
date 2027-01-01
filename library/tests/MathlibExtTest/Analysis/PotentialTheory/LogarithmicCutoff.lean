/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PotentialTheory.LogarithmicCutoff
import Mathlib.Tactic.NormNum

/-! # Values of the logarithmic cutoff in the plane -/

open MathlibExt.Analysis.PotentialTheory Metric

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def point (s : ℝ) : Plane := EuclideanSpace.single 0 s

/-- The center takes the constant value even though its distance is zero. -/
example :
    logarithmicCutoff le_rfl (0 : Plane) (1 / 2) (by norm_num) le_rfl 0 = 1 :=
  (logarithmicCutoff_spec le_rfl _ _ _ _ _).1 (mem_ball_self (by norm_num))

/-- The inner circle still has value one at the largest allowed radius. -/
example :
    logarithmicCutoff le_rfl (0 : Plane) (1 / 2) (by norm_num) le_rfl (point (1 / 2)) = 1 := by
  apply (logarithmicCutoff_spec le_rfl _ _ _ _ _).2.2.2
  norm_num [point, EuclideanSpace.single, PiLp.norm_single]

/-- At distance three quarters the cutoff uses its logarithmic branch. -/
example :
    logarithmicCutoff le_rfl (0 : Plane) (1 / 2) (by norm_num) le_rfl (point (3 / 4)) =
      Real.log (4 / 3) / Real.log 2 := by
  have h : point (3 / 4) ∈ ball (0 : Plane) 1 \ ball 0 (1 / 2) := by
    norm_num [point, EuclideanSpace.single, PiLp.norm_single, mem_ball]
  rw [(logarithmicCutoff_spec le_rfl _ _ _ _ _).2.1 h]
  norm_num [point, EuclideanSpace.single, PiLp.norm_single]

/-- The unit circle lies outside the open outer ball. -/
example :
    logarithmicCutoff le_rfl (0 : Plane) (1 / 2) (by norm_num) le_rfl (point 1) = 0 := by
  apply (logarithmicCutoff_spec le_rfl _ _ _ _ _).2.2.1
  norm_num [point, EuclideanSpace.single, PiLp.norm_single, mem_ball]

/-- Beyond the outer circle the value stays zero. -/
example :
    logarithmicCutoff le_rfl (0 : Plane) (1 / 4) (by norm_num) (by norm_num) (point 2) = 0 := by
  apply (logarithmicCutoff_spec le_rfl _ _ _ _ _).2.2.1
  norm_num [point, EuclideanSpace.single, PiLp.norm_single, mem_ball]
