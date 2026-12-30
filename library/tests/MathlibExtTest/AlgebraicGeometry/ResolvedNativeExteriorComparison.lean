/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedArtinAtlasModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedCotangentDifferentials
open MathlibExt.AlgebraicGeometry.DerivedMonoidalCoherenceModels
open MathlibExt.AlgebraicGeometry.DerivedSymplecticContractions
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.AlgebraicGeometry.DerivedCoefficientDualModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedCoherentExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorComparison
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

example
    (k : Type u) [CommRing k] [Algebra ℚ k]
    (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k) (D : AffineDRSystem Q)
    (A : SAlg k) (P : ResolvedCotangentModule N D A)
    (T : DerivedTensorModel (coefficientCategory N (Q.functor.obj A)) PUnit.unit)
    (unit : DGDerivedModules k (coefficientCategory N (Q.functor.obj A)))
    (unit_eq : unit.obj = regularModule (coefficientCategory N (Q.functor.obj A)) PUnit.unit)
    (B : CoherenceModel (coefficientCategory N (Q.functor.obj A)) PUnit.unit T unit unit_eq)
    (E : ModuleExteriorSquare (coefficientCategory N (Q.functor.obj A)) PUnit.unit
      T unit unit_eq B P.module)
    (W : NormalizedFormWedge (D.forms A))
    (C : ResolvedExteriorFormComparison N D A P T unit unit_eq B E W) (i : ℤ) :
    IsIso (HomologicalComplex.homologyMap C.map i) := by
  have := resolved_native_exterior_form_comparison_quasiIso
    k Q N D A P T unit unit_eq B E W C
  infer_instance

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
