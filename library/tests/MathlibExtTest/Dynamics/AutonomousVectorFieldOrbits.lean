/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.AutonomousVectorFieldOrbits

/-! # Tests for orbits and half-orbits of an autonomous equation -/

open Set TopologicalSpace
open scoped Manifold
open MathlibExt.Dynamics.AutonomousVectorField

namespace MathlibExtTest.Dynamics.AutonomousVectorFieldOrbits

variable {n : ℕ} (M : Opens (EuclideanSpace ℝ (Fin n)))
  (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : M)

-- Both half-orbits lie in the orbit.
example : forwardHalfOrbit M f x ⊆ orbit M f x :=
  image_mono inter_subset_left

example : backwardHalfOrbit M f x ⊆ orbit M f x :=
  image_mono inter_subset_left

-- When the maximal interval contains `0`, the point itself lies on its orbit.
example (h0 : (0 : ℝ) ∈ maximalMIntegralCurveDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)
      (fun y : M ↦ (f y : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) y)) x) :
    (x : EuclideanSpace ℝ (Fin n)) ∈ orbit M f x :=
  ⟨0, h0, congrArg Subtype.val (maximalMIntegralCurve_zero _ x)⟩

end MathlibExtTest.Dynamics.AutonomousVectorFieldOrbits
