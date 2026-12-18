/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Spherical.SphericalArmLemma
import Mathlib.Tactic.FinCases

/-! # Tests for spherical arm comparison -/

open InnerProductGeometry MetaMathlibExt.SphericalArm

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Point" => Metric.sphere (0 : E) 1
local notation "arc" =>
  @Dist.dist Point (@PseudoMetricSpace.toDist Point
    (@MetricSpace.toPseudoMetricSpace Point (sphereAngleMetricSpace E)))

-- A straight first hinge in the larger arm is allowed. Strict opening at its other
-- hinge still separates the endpoints strictly, not just weakly.
example (x y : Fin 4 → Point) (hx : IsConvexSphericalPolygon x) (hy : IsConvexSphericalPolygon y)
    (hs : ∀ i : Fin 3, arc (x i.castSucc) (x i.succ) = arc (y i.castSucc) (y i.succ))
    (hflat : sphericalAngle (y 1) (y 0) (y 2) = Real.pi)
    (hlt : sphericalAngle (x 2) (x 1) (x 3) < sphericalAngle (y 2) (y 1) (y 3)) :
    arc (x 0) (x 3) < arc (y 0) (y 3) := by
  obtain ⟨hle, heq⟩ := spherical_arm_comparison x y hx hy hs (by
    intro i
    fin_cases i
    · change sphericalAngle (x 1) (x 0) (x 2) ≤ sphericalAngle (y 1) (y 0) (y 2)
      rw [hflat]
      exact angle_le_pi _ _
    · exact hlt.le)
  exact lt_of_le_of_ne hle fun h ↦ hlt.ne (heq.mp h 1)
