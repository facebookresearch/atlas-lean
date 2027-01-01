/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ProjectiveReplacement
import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ResolvedDiagram

/-! # Projective replacement of the native geometric enveloping diagram -/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGReplacementIndex MathlibExt.CategoryTheory.DGModuleCells
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (C : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
  (SB : ScalarLinearitySource B.ring (affineProperProjection D B))
  (UL : CochainLiftModel B.ring)
  (T : SmallPerfectTestModel O L J C SB UL)
  (F : DGFrame B.ring (oppositeCategory T.category))
  {N : ShuffleAlgebraFunctor B.ring} (A : CommAlgCat.{u} B.ring)
  (Q : PullbackSystem.{u}) (FB : NativeFramePerfectTests O L J C D B SB UL T F)
  (SA : ScalarLinearitySource B.ring (baseCoefficientProjection D B A))
  (R : RawPullbackDGSource Q (coefficientSourceMap D B A) B.ring
    (affineProperProjection D B) (baseCoefficientProjection D B A) SB SA)
  (V : TestPullbackDGSource R (frameTestCategory UL F) FB.functor)
  (Y : GeometricEnvelopingYoneda O L J C D B SB UL T F (N := N) A Q FB SA R V)
  (I : CofibrantReplacement (qcohDGCategory O L J C SA))

/-- Construct one full projective diagram augmented to that same native geometric enveloping functor. -/
def native_geometric_projective_module_diagram :
  EnrichedModuleReplacementDiagram (qcohDGCategory O L J C SA)
    (largeOrdinaryEnvelope UL F N A) Y.functor I := by
  let W := largeOrdinaryEnvelope UL F N A
  let G := I.augmentation.comp (Cochains (LargeScalar B.ring)) Y.functor
  have h : cofibrantModulesToRaw (A := CommRingCat.of B.ring) W =
      DGFullSubcategory.inclusion (LargeScalar B.ring) := by
    apply EnrichedFunctor.ext _ (fun X ↦ (DGFullSubcategory.inclusion_obj _ X).symm)
    intro X Y
    rw [DGFullSubcategory.inclusion_map]
    exact Category.id_comp _
  let Z : Resolved G (cofibrantModulesToRaw (A := CommRingCat.of B.ring) W) := by
    rw [h]
    exact resolve G (fun i ↦ projectiveReplacement (G.obj i)) I.cofibrant
  exact ⟨Z.functor, Z.augmentation, Z.trivial⟩

end WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
