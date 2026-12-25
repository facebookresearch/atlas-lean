/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RealizationFaceTriangles

/-!
# Composition of ordinary realized edge isomorphisms

Check the public construction on the three edges of an arbitrary moduli two-simplex.
-/

set_option autoImplicit false

open WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted
open CategoryTheory AlgebraicGeometry
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ProperOrdinaryModuleRealization
open MathlibExt.AlgebraicGeometry.ProperOrdinaryGlueableRealization
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open scoped Simplicial

universe u
attribute [local instance] HasDerivedCategory.standard

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
    (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))
    {N : ShuffleAlgebraFunctor B.ring} {S : AffineScalarSystem N} (P : StrictPerfectSystem N S)
    (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)

example (A : CommAlgCat.{u} B.ring)
    (G : OrdinaryCoefficientGeometry O L J C D B SB UL T F (N := N) Q FB A)
    (R : OrdinaryModuleRealization O L J C D B SB UL T F Q FB A G)
    (M : ModuliSimplexModuleSources F P A)
    {x₀ x₁ x₂ : ((underivedModuliFunctor F P).obj A) _⦋0⦌}
    {e₀₁ : SSet.Edge x₀ x₁} {e₁₂ : SSet.Edge x₁ x₂} {e₀₂ : SSet.Edge x₀ x₂}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    realizedEdgeIso O L J C D B SB UL T F P Q FB A G R M e₀₁ ≪≫
      realizedEdgeIso O L J C D B SB UL T F P Q FB A G R M e₁₂ =
    realizedEdgeIso O L J C D B SB UL T F P Q FB A G R M e₀₂ :=
  (native_ordinary_realization_triangles O L J C D B SB UL T F P Q FB A G R M).triangle t
