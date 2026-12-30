/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGFrameSimplexModule

/-! # The module value and augmentation on an arbitrary moduli simplex -/

open CategoryTheory Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted

universe u

variable (k : Type u) [CommRing k] (T : DGCat k) (F : DGFrame k (oppositeCategory T))
  (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) (P : StrictPerfectSystem N S)
  (A : SAlg k) (n : SimplexCategory) (e : ((moduliFunctor F P).obj A).obj (op n))

local notation "U" => native_moduli_simplex_module k T F N S P A n e

example (x : F.diagram.obj n) (y : (coefficientCategory N A)ᵒᵖ) :
    (U).uncurried.module.toEnrichedFunctor.obj (moduleIndex _ _ x y) =
      ((simplexBimodule F P A n e).toEnrichedFunctor.obj x).toEnrichedFunctor.obj y :=
  (U).uncurried.value_eq x y

example (x : (frameEnvelope F (N := N) A n)ᵒᵖ) (j : ℤ) :
    Function.Surjective ((moduleComponent (U).replacement.augmentation x).f j) :=
  ((U).replacement.trivialFibration x).2 j
