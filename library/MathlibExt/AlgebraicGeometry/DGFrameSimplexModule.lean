/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ProjectiveReplacement
public import MathlibExt.CategoryTheory.DGBimoduleEnvelopingModule

/-!
# The projective module of a moduli simplex

Uncurry the bimodule on the entire frame term in degree `n`, then take the
projective replacement of that same module over the enveloping DG category.

Source: Toen--Vaquie math/0503269v5, Section3.1 pp36--37 and the DG-module
mapping-space description; original normalized DG/module source
revisions and licenses remain in the imported models.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open WantedExt.AlgebraicGeometry.DGBimoduleEnvelopingModelsWanted (dg_bimodule_enveloping_module)

universe u

/-- Construct the full uncurried/projective module carried by this same actual moduli simplex. -/
def native_moduli_simplex_module (k : Type u) [CommRing k]
    (T : DGCat k) (F : DGFrame k (oppositeCategory T))
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) (P : StrictPerfectSystem N S)
    (A : SAlg k) (n : SimplexCategory) (e : ((moduliFunctor F P).obj A).obj (op n)) :
  SimplexModulePoint F P A n e :=
  let U := dg_bimodule_enveloping_module k _ _ (simplexBimodule F P A n e)
  ⟨U, MathlibExt.CategoryTheory.DGModuleCells.projectiveReplacement U.module⟩

end WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
