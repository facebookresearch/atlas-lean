/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGFrameCoefficientConstructions

/-! # The coefficient coordinate of the native frame envelope maps -/

open CategoryTheory MonoidalCategory Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] (T : DGCat k) (F : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (A : SAlg k)

-- Both endpoints tensor the actual frame map on Hom complexes with the coefficient identity.
example (i : Fin 2) (p q : (F.diagram.obj ⦋0⦌)ᵒᵖ × coefficientCategory N A) :
    ((native_frame_envelope_retraction k T F N A).endpoint i).functor.map p q =
      (frameEndpoint F i).map q.1.unop p.1.unop ⊗ₘ 𝟙 _ := rfl

-- The common degeneracy acts on every Hom complex in the same way, with the direction reversed.
example (p q : (F.diagram.obj ⦋1⦌)ᵒᵖ × coefficientCategory N A) :
    (native_frame_envelope_retraction k T F N A).retraction.functor.map p q =
      (frameRetraction F).map q.1.unop p.1.unop ⊗ₘ 𝟙 _ := rfl
