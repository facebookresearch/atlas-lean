/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.UpperHalfPlane.HyperbolicArea

/-!
# Tests for hyperbolic areas of polygons in the upper half-plane
-/

@[expose] public section

open Real MeasureTheory Set UpperHalfPlane

namespace MathlibExtTest.Analysis.Complex.UpperHalfPlane.HyperbolicArea

-- The ideal triangle with vertices `-1`, `1` and `∞` has area `π`.
example : volume (regionAbove (0 - 1) (0 + 1) (semicircleHeight 0 1)) = ENNReal.ofReal π :=
  volume_regionAbove_semicircleHeight one_pos

-- The triangle with vertices `∞`, `e ^ {2 π i / 3}` and `e ^ {π i / 3}` (angles `π / 3`, `π / 3`
-- and `0`) has area `π / 3`, the area of the modular fundamental domain.
example : volume (regionAbove (0 - 1 * Real.cos (π / 3)) (0 + 1 * Real.cos (π / 3))
    (semicircleHeight 0 1)) = ENNReal.ofReal (π / 3) := by
  rw [volume_regionAbove_semicircleHeight_cos one_pos (by positivity) (by positivity)
    (by linarith [pi_pos])]
  congr 1
  ring

-- The triangle with two ideal vertices `-1` and `∞` and third vertex `i` (angles `0`, `0` and
-- `π / 2`) has area `π / 2`: the case `α = 0`.
example : volume (regionAbove (0 - 1 * Real.cos 0) (0 + 1 * Real.cos (π / 2))
    (semicircleHeight 0 1)) = ENNReal.ofReal (π / 2) := by
  rw [volume_regionAbove_semicircleHeight_cos one_pos le_rfl (by positivity)
    (by linarith [pi_pos])]
  congr 1
  ring

-- The ideal quadrilateral with vertices `-1`, `0`, `1` and `∞` has area `2 π`.
example : volume (idealPolygon (fun i : ℕ ↦ (i : ℝ) - 1) 2) = ENNReal.ofReal (2 * π) := by
  have h := volume_idealPolygon (xs := fun i : ℕ ↦ (i : ℝ) - 1) (m := 2)
    (fun i _ ↦ by push_cast; linarith)
  simpa using h

-- The area above a graph: above the horizontal line at height `1` over `(0, 1)` the area is `1`.
example : volume (regionAbove 0 1 fun _ ↦ 1) = 1 := by
  rw [volume_regionAbove measurable_const fun _ _ ↦ one_pos]
  simp

-- The two angles at the finite vertices of a triangle with one ideal vertex.
example : InnerProductGeometry.angle Complex.I
    (Complex.I * Complex.exp ((π / 4 : ℝ) * Complex.I)) = π / 4 :=
  (angle_I_tangent_semicircle (α := π / 4) (by positivity) (by positivity)
    (by linarith [pi_pos])).1

end MathlibExtTest.Analysis.Complex.UpperHalfPlane.HyperbolicArea
