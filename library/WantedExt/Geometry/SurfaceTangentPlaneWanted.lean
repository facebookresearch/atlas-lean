/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.FaryMilnorShared
public import Mathlib
public import MathlibExt.Geometry.SurfaceTangentPlane

@[expose] public section

namespace WantedExt.Geometry.SurfaceTangentPlaneWanted

/-!
# Tangent plane of a smooth embedded surface

The linear tangent plane of a smooth embedded surface `S ⊆ ℝ³` at `p ∈ S` is
the set of velocities at `p` of smooth paths in `S` through `p`. In any smooth
regular chart `s` with `s (u₀, v₀) = p`, it is the span of the partial
derivatives `s_u` and `s_v` at `(u₀, v₀)` — a two-dimensional vector space —
whose affine translate through `p` is the affine tangent plane.

Mathlib has `deriv`, `ContDiffOn`, `LinearIndependent` and `Module.finrank`,
but no API for surface charts or tangent planes.
-/

noncomputable section

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open scoped ContDiff

/-- **Affine tangent plane.** For a subset `S` of three-space and a point `p`, the set of points
`p + w` with `w` a tangent vector of `S` at `p`. For a smooth surface, Petrunin and Zamora
Barrera call this translate of the tangent plane through `p` the best planar approximation of
`S` at `p`.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, section "Tangent plane" (arXiv:2012.11814,
https://arxiv.org/abs/2012.11814). -/
def affineTangentPlane (S : Set Space) (p : Space) : Set Space :=
  (fun w : Space => p + w) '' tangentVectors S p

end

end WantedExt.Geometry.SurfaceTangentPlaneWanted
