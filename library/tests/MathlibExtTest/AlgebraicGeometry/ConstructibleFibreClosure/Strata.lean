/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure.Strata

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralArcCoverModels GeneralEtaleCoefficientModels
open ConstructibleFibreClosure

-- Apply the degreewise statement to literal termwise pullback.
example (Λ : Type) [Ring Λ]
    [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
    {X Y : QcqsScheme} (f : X.scheme ⟶ Y.scheme) (K : CoefficientComplexes Λ Y.scheme)
    (h : IsBoundedConstructible Λ S Y K) :
    IsBoundedConstructible Λ S X ((complexPullback Λ (S f)).obj K) :=
  bounded_inverse_image Λ S f K _ h (fun _ ↦ ⟨Iso.refl _⟩)
