/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleTransitionTests.BaseTest

open CategoryTheory AlgebraicGeometry SSet
open MathlibExt.AlgebraicGeometry GeneralEtaleCoefficientModels GeneralEtaleCoherentFamilies
open GeneralEtalePullbackCoherence ConstructibleTransitionTests
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

-- A cocartesian loop tests every cohomological degree along a single endomorphism.
example (Λ : Type) [Ring Λ]
    [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
    (U : ∀ X : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource X)
    (C : CoefficientPseudofunctorSource Λ S U) (D : DerivedCoefficientFamily Λ S U C)
    (x : CoefficientFamilies Λ S U C)
    (e : D.total.Edge (D.source.app _ (nerveEquiv.symm x)) (D.source.app _ (nerveEquiv.symm x)))
    (he : IsCocartesianEdge D.projection e.edge) :
    ∃ g : x.base ⟶ x.base, ∀ n : ℤ,
      Nonempty ((sourceComplex Λ S U C x).homology n ≅
        (sourceComplex Λ S U C (x.transport g)).homology n) := by
  obtain ⟨g, hg⟩ := exists_transport Λ S U C D e he
  exact ⟨g, fun n ↦ (hg n).map Iso.symm⟩
