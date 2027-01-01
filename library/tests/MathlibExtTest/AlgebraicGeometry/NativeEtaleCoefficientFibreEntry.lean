/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientFibreEntry

/-! # Tests for the fibre entry of native étale coefficients -/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry
open GeneralArcCoverModels GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence
open NativeEtaleCoefficientSourceModels

variable (Λ : Type) [Ring Λ]
    [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
    (U : ∀ Y : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
    (C : CoefficientPseudofunctorSource Λ S U) (X : QcqsScheme)
    {F G H : CoefficientComplexes Λ X.scheme}

example (f : F ⟶ G) :
    ((native_coefficient_fibre_entry Λ S U C X).functor.map f).base = 𝟙 (op X) := rfl

example (f : F ⟶ G) (g : G ⟶ H) :
    entryMorphism Λ S U C X (f ≫ g) = entryMorphism Λ S U C X f ≫ entryMorphism Λ S U C X g :=
  (native_coefficient_fibre_entry Λ S U C X).functor.map_comp f g
