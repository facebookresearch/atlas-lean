/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothDeRhamBettiBridge
import MathlibExt.AlgebraicGeometry.ManifoldDifferentialFormsExteriorTheory

/-!
# The exterior derivative of smooth forms on open sets

The exterior derivative of smooth global forms is smooth, linear and squares to zero
(`exteriorTheory`). On a smooth manifold modelled on `ℂ²ⁿ` as a real vector space, the same holds
for smooth real forms on every open set, and the exterior derivative commutes with restriction to
smaller open sets.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*
  (2nd ed., Ch. 14, Thm. 14.24)][lee2012] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted

open MathlibExt.AlgebraicGeometry ManifoldDifferentialForms
open HyperkahlerComplexStructures SmoothDeRhamBettiBridge
open scoped Manifold ContDiff

/-- The same for smooth forms on every open set, together with naturality
under restriction. -/
public instance localExteriorTheory (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Ambient n) M] [IsManifold 𝓘(ℝ, Ambient n) ∞ M] :
    LocalExteriorTheory n M where
  smooth _ _ α := Internal.isSmooth_exteriorDerivative α.2
  add _ _ α β := Internal.exteriorDerivative_add α.2 β.2
  smul _ _ c α := Internal.exteriorDerivative_smul c α.1
  square _ _ α := Internal.exteriorDerivative_exteriorDerivative α.2
  natural _ _ h _ α := Internal.exteriorDerivative_restrict h α.1

end WantedExt.AlgebraicGeometry.ManifoldDifferentialFormsWanted
