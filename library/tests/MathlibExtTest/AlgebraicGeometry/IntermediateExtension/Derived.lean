/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IntermediateExtension.Derived

/-! # Derived extension and the unit on bounded constructible objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open ComplexAnalytification PerverseSheaves IntermediateExtension

attribute [local instance] HasDerivedCategory.standard

variable {U X : ComplexScheme} [IsComplexVariety U] [IsComplexVariety X]
  (j : U ⟶ X) (h : Topology.IsOpenEmbedding (spaceMap j))

example (K : RationalDerived (space U)) : IsIso ((derivedAdjunction (adjunction h)).unit.app K) :=
  inferInstance

example (K : RationalDerived (space U)) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).obj ((extension h).mapDerivedCategory.obj K) ≅
      (extension h).obj ((DerivedCategory.homologyFunctor _ n).obj K) :=
  homologyIso _ _ _

example (hb : ∀ K : (boundedConstructible U).FullSubcategory,
    boundedConstructible X ((extension h).mapDerivedCategory.obj K.obj))
    (K : (boundedConstructible U).FullSubcategory) :
    K ≅ (restrict j).obj ((extend j h hb).obj K) :=
  (asIso (boundedAdjunction j h hb).unit).app K

example [PerverseSheafTheory U] [PerverseSheafTheory X] :
    (restrict j).IsTriangulated := inferInstance
