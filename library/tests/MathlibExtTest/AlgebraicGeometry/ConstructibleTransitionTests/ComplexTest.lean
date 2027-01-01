/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests.ComplexTest

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Pseudofunctor.Grothendieck
open MathlibExt.AlgebraicGeometry GeneralArcCoverModels GeneralEtaleCoefficientModels
open GeneralEtaleCoherentFamilies GeneralEtalePullbackCoherence ConstructibleTransitionTests

-- The cohomology test works for an arbitrary ring and every weak family arrow.
example (Λ : Type) [Ring Λ]
    [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
    (U : ∀ X : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource X)
    (C : CoefficientPseudofunctorSource Λ S U)
    {X Y : CoefficientFamilies Λ S U C} (h : X ⟶ Y) (hh : IsFamilyWeak Λ S U C h)
    (n : ℤ) :
    IsIso ((fibreTest (cohomology Λ S U C Y.base n)).map h) :=
  weak_test Λ S U C Y.base n h hh
