/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits

/-!
# Actual DG-frame interval/module source requests

The whole one-simplex module is obtained from the original complete
enriched functor.

Source: Toen--Vaquie math/0503269v5, Section3.1 pp36--37 and the DG-module
mapping-space description; original normalized DG/module source
revisions and licenses remain in the imported models.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open scoped Simplicial

universe u

/-- Construct the full uncurried/projective module carried by this same actual moduli simplex. -/
def_wanted native_moduli_simplex_module (k : Type u) [CommRing k]
    (T : DGCat k) (F : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) (P : StrictPerfectSystem N S)
    (A : SAlg k) (n : SimplexCategory) (e : ((moduliFunctor F P).obj A).obj (op n)) :
  SimplexModulePoint F P A n e

end WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
