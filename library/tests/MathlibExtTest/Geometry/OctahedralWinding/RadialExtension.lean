/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.OctahedralWinding.RadialExtension
import Mathlib.Tactic

open MathlibExt.Geometry.OctahedralWinding
open Set Filter Topology

open MathlibExt.Geometry.InscribedRegularOctahedronWanted
open scoped Manifold ContDiff

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

example : direction 0 = north := by simp [direction]

example (s : Sphere2) : fderiv ℝ project s s = 0 := by
  simpa [norm_radial] using project_split s s

example {f : Sphere2 → Space3} (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (s : Sphere2) (v : Space3) (ht : fderiv ℝ norm (s : Space3) v = 0)
    (hz : fderiv ℝ (radial f) s v = 0) : v = 0 := by
  simpa [ht] using radial_kernel hf s v hz
