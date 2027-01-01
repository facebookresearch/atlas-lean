/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.SphereTube
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open MathlibExt.Geometry.InscribedRegularOctahedronWanted
open scoped Manifold ContDiff

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

example {f : Sphere2 → Space3} (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) : fderiv ℝ (tube f) s s = crossDirection f s := by
  simp [tube_derivative hf, radial_self hf, norm_radial]

example {f : Sphere2 → Space3} (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ g : Coord 3 → Space3, ∀ s : Sphere2, g (coords (f s)) = s := by
  obtain ⟨_, g, _, hU, _, _, hi, _⟩ := tube_inverse hf
  refine ⟨g, fun s => ?_⟩
  rw [← tube_unit, hi (hU s.property)]
