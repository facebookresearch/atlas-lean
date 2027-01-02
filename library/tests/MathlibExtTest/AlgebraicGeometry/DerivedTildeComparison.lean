/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedTildeComparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AffineDerivedCoefficientModules
open MathlibExt.AlgebraicGeometry.FourierMukai
open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{0}] [HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  {R S : CommRingCat.{0}} (g : R ⟶ S) (P : CochainComplex (ModuleCat.{0} R) ℤ)

-- The comparison applies to arbitrary ring maps and unbounded complexes.
example : (derivedPullback (Spec.map g)).obj ((derivedTilde R).obj (DerivedCategory.Q.obj P)) ≅
    (derivedTilde S).obj ((derivedScalarExtension g).obj (DerivedCategory.Q.obj P)) :=
  (derivedTildeComparison g).comparison.app (DerivedCategory.Q.obj P)

example : (derivedPullback (Spec.map g)).map ((derivedTildeFactors R).hom.app P) ≫
      (derivedPullbackCounit (Spec.map g)).app (tildeComplex R P) ≫
      DerivedCategory.Q.map (cochainComparison g P).hom =
    (derivedTildeComparison g).comparison.hom.app (DerivedCategory.Q.obj P) ≫
      (derivedTilde S).map ((derivedScalarExtensionCounit g).app P) ≫
      (derivedTildeFactors S).hom.app (scalarComplex g P) :=
  (derivedTildeComparison g).normalization P
