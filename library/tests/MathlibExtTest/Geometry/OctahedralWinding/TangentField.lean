/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.TangentField
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open MathlibExt.Geometry.InscribedRegularOctahedronWanted
open scoped Manifold ContDiff

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

example {f : Sphere2 → Space3} (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    fderiv ℝ (radial f) (-north : Sphere2) north = 0 :=
  (tangent_zero hf _).mpr (.inr rfl)

example {f : Sphere2 → Space3} {T : Coord 3 → Coord 3}
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (hT : ContDiff ℝ ∞ T)
    (ht : ∀ s : Sphere2, T (coords (f s)) = fderiv ℝ (radial f) s north)
    (v : Space3) : fderiv ℝ T (coords (f (-north)))
      (fderiv ℝ (radial f) (-north : Sphere2) v) =
        fderiv ℝ (radial f) (-north : Sphere2) v := by
  simpa using tangent_derivative hf hT ht (-north) (c := -1) (by simp) v
