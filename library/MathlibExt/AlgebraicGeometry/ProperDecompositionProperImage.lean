/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperDecomposition
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesConstructibleConstantSheaf
import MathlibExt.AlgebraicGeometry.ConstructibleComplexesProperPushforward

/-!
# The proper direct image of the constant sheaf

Let `f : X ⟶ Y` be a proper morphism of complex varieties and `d` a natural number. The derived
direct image `Rf_* ℚ_X[d]` of the rational constant sheaf on the complex points of `X`, placed in
degree `-d`, is bounded constructible (`normalizedDirectImage_constructible`): the constant sheaf is
bounded constructible (`constructible_constantSheaf`), and derived direct images under proper
morphisms of complex varieties preserve bounded constructibility
(`constructible_proper_pushforward`). The definition `properImage` is this direct image as an object
of the bounded constructible category.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperDecompositionWanted

open CategoryTheory
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves ProperDecomposition

attribute [local instance] HasDerivedCategory.standard

/-- The proper direct image `Rf_* ℚ_X[d]` of the constant sheaf is bounded
constructible: the constant sheaf of a complex variety is constructible, and
proper direct image preserves bounded constructibility. -/
public theorem normalizedDirectImage_constructible (X Y : ComplexScheme)
    [IsComplexVariety X] [IsComplexVariety Y] (d : ℕ) (f : X ⟶ Y)
    [IsProper f.left] :
    boundedConstructible Y (ConstructibleComplexes.normalizedDirectImage ℚ X Y f d) :=
  ConstructibleComplexesWanted.constructible_proper_pushforward ℚ X Y f _
    (ConstructibleComplexesWanted.constructible_constantSheaf ℚ X _)

/-- The image `Rf_* ℚ_X[d]` of a proper map of complex varieties, as an object
of the bounded constructible category. -/
public def properImage (X Y : ComplexScheme) [IsComplexVariety X]
    [IsComplexVariety Y] (d : ℕ) (f : X ⟶ Y) [IsProper f.left] :
    (boundedConstructible Y).FullSubcategory :=
  constructibleImage X Y f d (normalizedDirectImage_constructible X Y d f)

end WantedExt.AlgebraicGeometry.ProperDecompositionWanted
