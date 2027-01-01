/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.SpherePoles
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open MathlibExt.Geometry.InscribedRegularOctahedronWanted
open scoped Manifold ContDiff

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

example {f : Sphere2 → Space3} (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ φ : Coord 3 → ℝ, ContDiff ℝ ∞ φ ∧ ∀ s : Sphere2,
      φ (coords (f s)) = 0 ∧ fderiv ℝ φ (coords (f s)) ≠ 0 := by
  obtain ⟨φ, _, _, H, hz, _⟩ := sphere_poles hf
  refine ⟨φ, H.scalar, fun s => ?_⟩
  have h := (hz (coords (f s))).mpr ⟨s, rfl⟩
  refine ⟨h, fun he => ?_⟩
  have h' := H.positive _ h
  simp [he] at h'
