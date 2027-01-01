/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.SurfaceTangentPlaneWanted

/-!
# Squared speed in surface coordinates

The target expresses squared speed both as a quadratic form in the Jacobian and in terms
of the two partial derivatives of a surface chart.
-/

namespace WantedExt.Geometry.SurfaceTangentPlaneWanted

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open scoped Matrix RealInnerProductSpace

/-- **Squared speed in surface coordinates.** Let `X` be a smooth regular chart of a subset
`S` of Euclidean three-space on an open set `U` in the plane. At `p ∈ U`, let `J` be the
matrix of `DX(p)` in the standard bases and put `g = Jᵀ J`. For the partial derivatives
`Xᵤ, Xᵥ` at `p`, write `E = Xᵤ · Xᵤ`, `F = Xᵤ · Xᵥ` and `G = Xᵥ · Xᵥ` using Euclidean
inner products. For every column `w = (a, b)ᵀ` with real entries, the squared Euclidean
norm of `DX(p)w` equals `wᵀ g w`, which equals `Ea² + 2Fab + Gb²`.

Source: [J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*,
ETH Zürich lecture notes, 12 January 2011 (§2.1, derivation of (2.6) using (2.5), p. 86)
(not read; unverified)][robbin2011differential]. -/
public theorem_wanted surfaceChart_squared_speed {S : Set Space} {X : ℝ × ℝ → Space}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (_hchart : IsSurfaceChart S X U) (_hp : p ∈ U)
    (a b : ℝ) :
    let D := fderiv ℝ X p
    let J := LinearMap.toMatrix (Module.Basis.finTwoProd ℝ)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis D.toLinearMap
    let g := Jᵀ * J
    let w := ![a, b]
    let E := ⟪chartPartialU X p, chartPartialU X p⟫
    let F := ⟪chartPartialU X p, chartPartialV X p⟫
    let G := ⟪chartPartialV X p, chartPartialV X p⟫
    ‖D (a, b)‖ ^ 2 = w ⬝ᵥ (g *ᵥ w) ∧
      w ⬝ᵥ (g *ᵥ w) = E * a ^ 2 + 2 * F * a * b + G * b ^ 2

end WantedExt.Geometry.SurfaceTangentPlaneWanted
