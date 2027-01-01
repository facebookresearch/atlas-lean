/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PointLineIncidences

namespace MathlibExt.Geometry

open GallaiTriangleLineArrangementErdosProblem209Wanted (IsLine)
open SzemerediTrotter.IncidenceAlgebra (Plane)

variable (P : Finset Plane) (L : Finset {ℓ : AffineSubspace ℝ Plane // IsLine ℓ})
    (p : Plane) (ℓ : {ℓ : AffineSubspace ℝ Plane // IsLine ℓ})

example : (p, ℓ) ∈ pointLineIncidences P L ↔ p ∈ P ∧ ℓ ∈ L ∧ p ∈ ℓ.val := by
  simp [pointLineIncidences, and_assoc]

open Classical in
example : (pointLineIncidences {p} {ℓ}).card = (if p ∈ ℓ.val then 1 else 0) := by
  simp [pointLineIncidences, Finset.filter_singleton, apply_ite Finset.card]

example : (pointLineIncidences ∅ L).card = 0 := by simp [pointLineIncidences]

example : (pointLineIncidences P ∅).card = 0 := by simp [pointLineIncidences]

end MathlibExt.Geometry
