/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.SmoothDeRhamBettiBridge

/-!
# Calculus of the chart-defined differential forms

`ExteriorTheory` records the basic laws of the exterior derivative on smooth global forms;
`LocalExteriorTheory` adds the corresponding local laws and compatibility with restriction.
`WedgeTheory` records smoothness of the constant unit form and the pointwise wedge product.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*
  (2nd ed., Ch. 14, Thm. 14.24)][lee2012] (not read; unverified).
* TauCetiProject/TauCeti, revision `62bbc0596dc3539d488232e4e924a338548ea0a9`,
  `TauCeti/Geometry/Manifold/DifferentialForm/` (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted

open MathlibExt.AlgebraicGeometry
open ManifoldDifferentialForms KahlerClassGeometry CoordinateFormIntegrals
open HyperkahlerComplexStructures SmoothDeRhamBettiBridge
open scoped Manifold ContDiff

/-- The exterior derivative of smooth global forms on a smooth manifold over
`ℝ` or `ℂ` is smooth, linear and squares to zero. -/
public instance_wanted exteriorTheory (k : Type) [RCLike k] (E : Type)
    [NormedAddCommGroup E] [NormedSpace k E] (M : Type) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(k, E) ∞ M] :
    ExteriorTheory k E M

/-- The same for smooth forms on every open set, together with naturality
under restriction. -/
public instance_wanted localExteriorTheory (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Ambient n) M] [IsManifold 𝓘(ℝ, Ambient n) ∞ M] :
    LocalExteriorTheory n M

/-- The pointwise wedge of smooth forms is smooth, and the constant function
`1` is a smooth `0`-form. -/
public instance_wanted wedgeTheory (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [ExteriorTheory ℝ (Coordinates n) M] :
    WedgeTheory n M

end WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
