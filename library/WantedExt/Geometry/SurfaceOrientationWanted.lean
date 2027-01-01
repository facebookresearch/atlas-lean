/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Module.Normalize
public import MathlibExt.Geometry.SurfaceOrientation

/-!
# Chart normals and tangent frames on oriented surfaces

These targets concern the regularity and sign of the chosen normal and the positive
quarter-turn it induces. Neither smoothness nor a chart sign is part of the orientation data.
-/

namespace MathlibExt.Geometry.SurfaceOrientation

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem (Space)
open WantedExt.Geometry.SurfaceTangentPlaneWanted
open scoped ContDiff

/-- **Smoothness and chart sign of a continuous unit normal.** Let `S` be a smooth embedded
surface without boundary in oriented Euclidean three-space with a continuous choice of unit
normal. In any smooth regular chart `s` on an open planar set `U`, the normal in coordinates
is smooth on `U`. If `U` is connected it agrees throughout `U` with the normalized cross
product of the first and second chart partial derivatives, or throughout with its negative.
The representative `N` in coordinates is unconstrained outside `U`.

Source: ATLAS, *Orienting a smooth surface in three-space*, first paragraph, citing
[A. Petrunin and S. Zamora Barrera, *What is differential geometry?: curves and surfaces*
(v7, §§8B, 9A, 9F, pp. 76–77, 82–83, 88–89)][petruninZamora2025curves] (not read; unverified). -/
public theorem_wanted normal_in_chart {S : Set Space} (o : SurfaceOrientation S)
    {s : ℝ × ℝ → Space} {U : Set (ℝ × ℝ)} (hs : IsSurfaceChart S s U) :
    let ν : ℝ × ℝ → Space := fun q => NormedSpace.normalize
      (WithLp.toLp 2 (crossProduct (chartPartialU s q) (chartPartialV s q)))
    ∃ N : ℝ × ℝ → Space, (∀ q, ∀ hq : q ∈ U, N q = o.val ⟨s q, hs.maps_into hq⟩) ∧
      ContDiffOn ℝ ∞ N U ∧ (IsConnected U → Set.EqOn N ν U ∨ Set.EqOn N (-ν) U)

/-- **Positive quarter-turn on the tangent plane.** Let `S` be a smooth embedded surface
without boundary in oriented Euclidean three-space with continuous unit normal `n`. At any
point `p` the map `J v = n(p) × v` takes tangent vectors to tangent vectors and squares to
minus the identity there. For a unit tangent vector `v`, the pair `v, J v` is a positive
tangent basis and the triple `v, J v, n(p)` is orthonormal for the Euclidean inner product.

Source: ATLAS, *Orienting a smooth surface in three-space*, second paragraph, citing Tau Ceti,
*Riemannian surfaces: orientation and corner conventions* (8cc2f79, lines 93–118)
(not read; unverified). -/
public theorem_wanted quarterTurn_frame {S : Set Space} (o : SurfaceOrientation S)
    (p : S) (v : Space) (_hv : v ∈ tangentVectors S p.val) :
    let J := o.quarterTurn p
    J v ∈ tangentVectors S p.val ∧ J (J v) = -v ∧
      (‖v‖ = 1 → o.IsPositiveBasis p v (J v) ∧ Orthonormal ℝ ![v, J v, o.val p])

end MathlibExt.Geometry.SurfaceOrientation
