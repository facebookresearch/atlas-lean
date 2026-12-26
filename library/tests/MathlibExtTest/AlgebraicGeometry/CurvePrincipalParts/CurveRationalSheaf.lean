/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurveRationalSheaf

/-!
# Splitting a monomorphism from the sheaf of rational functions
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {X : Scheme.{u}} [IsIntegral X] {M : X.Modules} (i : rationalFunctions X ⟶ M)
    [Mono i] : ∃ r : M ⟶ rationalFunctions X, i ≫ r = 𝟙 _ :=
  (rational_injective X).factors (𝟙 _) i
