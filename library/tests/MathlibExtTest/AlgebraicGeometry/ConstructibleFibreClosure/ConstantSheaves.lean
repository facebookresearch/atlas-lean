/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ConstructibleFibreClosure.ConstantSheaves

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralEtaleCoefficientModels ConstructibleFibreClosure

-- Exact inverse image needs no finiteness assumption on the ring.
example (Λ : Type) [Ring Λ]
    [∀ X : Scheme.{0}, HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y), EtalePullbackSource Λ f)
    {X Y : Scheme.{0}} (f : X ⟶ Y) (F : CoefficientSheaves Λ Y)
    (h : IsFiniteLocallyConstant Λ S Y F) :
    IsFiniteLocallyConstant Λ S X ((pullback Λ (S f)).obj F) :=
  finite_inverse_image Λ S f F h _ (Iso.refl _)
