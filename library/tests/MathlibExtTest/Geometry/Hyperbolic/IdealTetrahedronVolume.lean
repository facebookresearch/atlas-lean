/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.IdealTetrahedronVolume

open Real MeasureTheory UpperHalfSpace MathlibExt.Hyperbolic
  MathlibExt.Hyperbolic.InscribedPolygon MathlibExt.Hyperbolic.UpperHalfSpace

namespace MathlibExtTest.Geometry.Hyperbolic.IdealTetrahedronVolume

/-! Inscribed polygons. -/

example : IsHalfCentralAngles 5 fun _ ↦ π / 5 := IsHalfCentralAngles.regular 5 (by norm_num)

/-- The vertex `1` of the regular hexagon lies on its first side line. -/
example : Real.cos (vertexAngle (fun _ ↦ π / 6) 0) * Real.cos (sideAngle (fun _ ↦ π / 6) 0) +
    Real.sin (vertexAngle (fun _ ↦ π / 6) 0) * Real.sin (sideAngle (fun _ ↦ π / 6) 0) =
      Real.cos (π / 6) :=
  (vertex_mem_side 0).1

/-- Every vertex of the regular hexagon satisfies the inequality of its second side. -/
example (m : ℕ) (hm : m ≤ 6) :
    Real.cos (vertexAngle (fun _ ↦ π / 6) m - sideAngle (fun _ ↦ π / 6) 1) ≤ Real.cos (π / 6) :=
  (IsHalfCentralAngles.regular 6 (by norm_num)).vertex_cos_le (j := 1) hm (by norm_num)

/-! Regular ideal polygon cones: the regular ideal tetrahedron, and half of the regular ideal
octahedron. -/

example : hyperbolicVolume (idealPolygonCone 3 fun _ ↦ π / 3) =
    ENNReal.ofReal (3 * lobachevsky (π / 3)) := by
  simpa using hyperbolicVolume_regular_idealPolygonCone 3 (by norm_num)

example : hyperbolicVolume (idealPolygonCone 4 fun _ ↦ π / 4) =
    ENNReal.ofReal (4 * lobachevsky (π / 4)) := by
  simpa using hyperbolicVolume_regular_idealPolygonCone 4 (by norm_num)

/-! An ideal tetrahedron over an acute triangle: its volume is the sum of `Л` over the half
central angles, which are the angles of the triangle. -/

example {θ₀ θ₁ θ₂ : ℝ} (h0 : 0 < θ₀) (h1 : 0 < θ₁) (h2 : 0 < θ₂) (h0' : θ₀ < π / 2)
    (h1' : θ₁ < π / 2) (h2' : θ₂ < π / 2) (hs : θ₀ + θ₁ + θ₂ = π) :
    hyperbolicVolume (idealPolygonCone 3 (triangleAngles θ₀ θ₁ θ₂)) =
      ENNReal.ofReal (lobachevsky θ₁ + lobachevsky θ₂ + lobachevsky θ₀) := by
  obtain ⟨a0, a1, a2⟩ := MathlibExt.Hyperbolic.angles_inscribed_triangle h0 h1 h2 h0' h1' hs
  rw [hyperbolicVolume_idealTetrahedron_of_acute h0 h1 h2 h0' h1' h2' hs, a0, a1, a2]

end MathlibExtTest.Geometry.Hyperbolic.IdealTetrahedronVolume
