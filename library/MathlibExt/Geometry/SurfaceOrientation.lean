/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.ContinuousMap.Basic
public import MathlibExt.Geometry.SurfaceTangentPlane

/-!
# Orientations of embedded surfaces in three-space

The normal is a continuous map on the surface itself. The order of the factors in each
cross product fixes both the positive tangent bases and the direction of the quarter-turn.
-/

@[expose] public section

namespace MathlibExt.Geometry

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem (Space)
open WantedExt.Geometry.SurfaceTangentPlaneWanted (IsSurfaceChart tangentVectors)
open scoped RealInnerProductSpace

/-- **Orientation of an embedded surface.** An orientation of `S` in standard oriented
Euclidean three-space consists of a continuous map `n` on `S` with unit values perpendicular
to every tangent vector at the corresponding point. Tangent vectors are velocities of smooth
curves locally in `S`. The surface is smooth, embedded and without boundary: each point lies
in the image of a smooth regular chart on an open planar domain. The chart condition is a
property, not a choice of atlas, and the normal has no values to choose outside `S`.

Source: ATLAS, *Orienting a smooth surface in three-space*, first paragraph, citing
[A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*
(v7, §§8B, 9A, 9F, pp. 76–77, 82–83, 88–89)][petruninZamora2025curves] (not read; unverified). -/
def SurfaceOrientation (S : Set Space) :=
  { n : C(↥S, Space) // ∀ p : S,
    (∃ (s : ℝ × ℝ → Space) (U : Set (ℝ × ℝ)), IsSurfaceChart S s U ∧ p.val ∈ s '' U) ∧
    ‖n p‖ = 1 ∧ ∀ v ∈ tangentVectors S p.val, ⟪n p, v⟫ = 0 }

namespace SurfaceOrientation

variable {S : Set Space}

/-- **Positive tangent basis.** For an oriented smooth embedded surface without boundary in
Euclidean three-space, `u,v` form a positive basis at `p` if they are tangent there and the
scalar triple product of the chosen normal with `u × v` is strictly positive.

Source: ATLAS, *Orienting a smooth surface in three-space*, first paragraph, citing Tau Ceti,
*Riemannian surfaces: orientation and corner conventions* (8cc2f79, lines 93–118)
(not read; unverified). -/
def IsPositiveBasis (o : SurfaceOrientation S) (p : S) (u v : Space) : Prop :=
  u ∈ tangentVectors S p.val ∧ v ∈ tangentVectors S p.val ∧
    0 < ⟪o.val p, WithLp.toLp 2 (crossProduct u v)⟫

/-- **Cross product with the chosen unit normal.** For an oriented smooth embedded surface
without boundary in Euclidean three-space, put `Jₚ v = n(p) × v`. This formula is defined on
all ambient vectors; the tangent plane is the domain of the quarter-turn interpretation.

Source: ATLAS, *Orienting a smooth surface in three-space*, second paragraph, citing Tau Ceti,
*Riemannian surfaces: orientation and corner conventions* (8cc2f79, lines 93–118)
(not read; unverified). -/
noncomputable def quarterTurn (o : SurfaceOrientation S) (p : S) (v : Space) : Space :=
  WithLp.toLp 2 (crossProduct (o.val p) v)

end SurfaceOrientation

end MathlibExt.Geometry
