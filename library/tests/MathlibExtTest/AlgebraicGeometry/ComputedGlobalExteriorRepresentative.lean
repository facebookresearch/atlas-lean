/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ComputedGlobalExteriorRepresentative

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedArtinAtlasModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedCotangentDifferentials
open MathlibExt.AlgebraicGeometry.DerivedMonoidalCoherenceModels
open MathlibExt.AlgebraicGeometry.DerivedSymplecticContractions
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedGlobalMixedModels
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedCoherentExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorComparison
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

universe u

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]
    (Q : AlgebraReplacementFunctor k) (D : AffineDRSystem Q)
    (NC : NegativeCyclicDiagram D.functor (2 : ℤ))
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) (M : AffineModuleFibration N S)
    (U : RegularUnitSystem M) (R : RawModuleRealization M) (L : CochainLiftModel k)
    (X : DerivedStack Q) (geometric : IsDerivedArtin X) (lfp : IsLocallyOfFinitePresentationStack X)
    (G : QCohEnhancement M U X.functor) (CY : CotangentContext R G)
    (H : CoherentMonoidalEnhancement G) (E : ExteriorSquare H CY.cotangent.object)
    (B : UniversalExteriorFamilies D L X.functor G CY H E) (C : CoherentExteriorCone B)
    (FF : GlobalNCModel D 2 NC X.functor)
    (FP : GlobalNCModel D 2 NC (affineParameterPrestack Q X.functor))
    [PreservesLimit FP.ordinary.diagram (coefficientWeightFunctor k)]
    [QuasiIso (coefficientWeightPullback (affineParameterPoint Q X.functor) FF FP)]

local notation "η" => computed_global_exterior_representative k Q D NC N S M U R L X
  geometric lfp G CY H E B C FF FP

-- The representative is a cochain map into the original weight complex, with shift −2.
noncomputable example :
    globalHom G E.object ⟶ ((globalToCoefficients k).obj (weightComplex FF))⟦-2⟧ := (η).map

-- Restricting back to the parameter prestack recovers the given cone's limit map.
example : DerivedCategory.Q.map (η).map ≫
    DerivedCategory.Q.map (coefficientWeightPullback (affineParameterPoint Q X.functor) FF FP) =
      DerivedCategory.Q.map (parameterExteriorComparison C FP) :=
  (Iso.eq_comp_inv (asIso (DerivedCategory.Q.map
    (coefficientWeightPullback (affineParameterPoint Q X.functor) FF FP)))).mp (η).normalized

#print axioms computed_global_exterior_representative
