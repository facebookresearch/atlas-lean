/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.SphericalCap

namespace SphericalCapTest

open MathlibExt.Geometry.SphericalCapDiscrepancyErdosProblem988Wanted

/-- A point lies in the cap with pole `v` and height `t` exactly when `t ≤ ⟪x, v⟫`. -/
example (v x : UnitSphere) (t : ℝ) :
    x ∈ sphericalCap v t ↔
      t ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :=
  Iff.rfl

/-- Raising the height shrinks the cap. -/
example (v : UnitSphere) {s t : ℝ} (h : t ≤ s) : sphericalCap v s ⊆ sphericalCap v t :=
  fun _ hx => le_trans h hx

/-- The empty set has normalized area zero. -/
example : normalizedArea (∅ : Set UnitSphere) = 0 := by
  simp [normalizedArea]

end SphericalCapTest
