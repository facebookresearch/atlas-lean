/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.InscribedRegularOctahedronSphere

/-!
# Tests for the unit two-sphere

A point of `Sphere2` has norm one, and the first standard basis vector gives such a point.
-/

namespace MathlibExtTest.Geometry.InscribedRegularOctahedronSphere

open MathlibExt.Geometry.InscribedRegularOctahedronWanted

-- Every point of the two-sphere has norm one.
example (x : Sphere2) : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  norm_eq_of_mem_sphere x

-- The first standard basis vector lies on the two-sphere.
example : Nonempty Sphere2 :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

end MathlibExtTest.Geometry.InscribedRegularOctahedronSphere
