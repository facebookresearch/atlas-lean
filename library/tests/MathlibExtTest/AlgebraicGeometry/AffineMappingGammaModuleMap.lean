/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.AffineMappingGammaModuleMap
import Batteries.Tactic.Lint

/-! # Diagnostics for the affine gamma module map -/

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedPrestackEvaluation
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedSourcedOrientations
open MathlibExt.AlgebraicGeometry.DerivedSourceMappingTangents
open MathlibExt.AlgebraicGeometry.DerivedSourceMappingCoefficientMaps
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open WantedExt.AlgebraicGeometry.DerivedSourceMappingWanted

universe u

/-- The native map acts by the prescribed comparison on every cochain degree of the unit. -/
example {k : Type u} [CommRing k] [Algebra ℚ k]
    {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q}
    {NC : NegativeCyclicDiagram D.functor (2 : ℤ)} {N : ShuffleAlgebraFunctor k}
    {S : AffineScalarSystem N} {M : AffineModuleFibration N S} {U : RegularUnitSystem M}
    {R : RawModuleRealization M} {L : CochainLiftModel k} {V : NerveLiftModel L}
    {X F : Prestack k} {RF : FibrantReplacement F} (E : EvaluationModel Q X F RF)
    (B : MappingTangentSources (U := U) (R := R) (L := L) (D := D) (NC := NC) E)
    (BX : SourcedScalarFamily M U R Q L V X) (h : IsSourcedOCompact BX.family)
    (A : SAlg k) (f : affineMapping k Q A ⟶ mappingPrestackFunctor k Q X F RF)
    (C : AffineMappingGammaSources E B BX.family.model A f) (n : ℤ) :
    let m := native_affine_mapping_gamma_module_map E B BX h A f C
    (moduleComponent m.map (op (coefficientObject L N A))).f n =
      (affineGammaValueMap E B BX.family.model A f C m.closed).f n :=
  congrArg (fun φ ↦ φ.f n) (native_affine_mapping_gamma_module_map E B BX h A f C).normalized

#print axioms native_affine_mapping_gamma_module_map

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.AffineMappingGammaModuleMap
