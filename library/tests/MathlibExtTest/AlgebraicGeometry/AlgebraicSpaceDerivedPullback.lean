/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AlgebraicSpaceDerivedPullback

/-!
# Tests for the derived inverse image along a morphism of algebraic spaces

A choice of inverse image functors on modules for all morphisms of algebraic spaces determines a
system of derived inverse images. The derived inverse image is the total left derived functor of the
inverse image on modules.
-/

@[expose] public section

open CategoryTheory MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites

universe u

namespace MathlibExtTest.AlgebraicGeometry.AlgebraicSpaceDerivedPullback

attribute [local instance] HasDerivedCategory.standard

example [SourceTheory.{u}]
    (P : ∀ {X Y : SourceSpace.{u}} (f : X ⟶ Y), ModulePullbackSource f) : PullbackSystem.{u} where
  module := P
  derived f := native_algebraic_space_pullback_derivation _ _ f (P f)

example (X Y : SourceSpace.{u}) [SiteSource X] [SiteSource Y] (f : X ⟶ Y)
    (P : ModulePullbackSource f) :
    (derivedPullback (native_algebraic_space_pullback_derivation X Y f P)).IsLeftDerivedFunctor
      (derivedPullbackCounit (native_algebraic_space_pullback_derivation X Y f P))
      (HomologicalComplex.quasiIso (Modules Y) (.up ℤ)) :=
  have := (native_algebraic_space_pullback_derivation X Y f P).hasLeftDerived
  inferInstanceAs (((pullbackBeforeDeriving P).totalLeftDerived DerivedCategory.Q
    (HomologicalComplex.quasiIso (Modules Y) (.up ℤ))).IsLeftDerivedFunctor
      ((pullbackBeforeDeriving P).totalLeftDerivedCounit DerivedCategory.Q
        (HomologicalComplex.quasiIso (Modules Y) (.up ℤ)))
      (HomologicalComplex.quasiIso (Modules Y) (.up ℤ)))

end MathlibExtTest.AlgebraicGeometry.AlgebraicSpaceDerivedPullback
