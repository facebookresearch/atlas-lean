/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.IdealTetrahedronMaximalVolume

open Real MeasureTheory UpperHalfSpace MathlibExt.Hyperbolic
  MathlibExt.Hyperbolic.InscribedPolygon MathlibExt.Hyperbolic.UpperHalfSpace

namespace MathlibExtTest.Geometry.Hyperbolic.IdealTetrahedronMaximalVolume

/-- The ideal tetrahedron over the equilateral triangle has volume `3 Л(π/3)`. -/
example : hyperbolicVolume (idealPolygonCone 3 (triangleAngles (π / 3) (π / 3) (π / 3))) =
    ENNReal.ofReal (3 * lobachevsky (π / 3)) := by
  rw [hyperbolicVolume_idealTetrahedron_eq_sum (by positivity) (by positivity) (by positivity)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by ring)]
  congr 1; ring

/-- The tetrahedron over the right isosceles triangle has smaller volume than the regular one. -/
example : hyperbolicVolume (idealPolygonCone 3 (triangleAngles (π / 4) (π / 4) (π / 2))) <
    hyperbolicVolume (idealPolygonCone 3 fun _ ↦ π / 3) := by
  have hpi := pi_pos
  refine lt_of_le_of_ne (hyperbolicVolume_idealTetrahedron_le (by positivity) (by positivity)
    (by positivity) (by linarith) (by linarith) (by ring)) fun h ↦ ?_
  have := ((hyperbolicVolume_idealTetrahedron_eq_iff (by positivity) (by positivity)
    (by positivity) (by linarith) (by linarith) (by ring)).1 h).1
  linarith

/-- An obtuse ideal tetrahedron has positive volume. -/
example : 0 < hyperbolicVolume (idealPolygonCone 3 (triangleAngles (π / 8) (π / 4) (5 * π / 8))) :=
  hyperbolicVolume_idealTetrahedron_pos (by positivity) (by positivity) (by positivity)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by ring)

example : hyperbolicVolume (idealPolygonCone 3 fun _ ↦ π / 3) =
    ENNReal.ofReal (3 * lobachevsky (π / 3)) := hyperbolicVolume_regular_idealTetrahedron

end MathlibExtTest.Geometry.Hyperbolic.IdealTetrahedronMaximalVolume
