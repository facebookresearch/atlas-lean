/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ResolvedDiagram

/-! # `Q.cofibrant` assembles chosen pointwise Yoneda replacements into one augmented diagram -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGReplacementIndex
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels

namespace MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels

universe u

/-- Assemble the native enriched diagram from replacements of the individual restricted Yoneda
modules. Cofibrancy of the given index enforces compatibility on every homogeneous arrow. -/
def yonedaReplacementDiagramOfPointwise
    (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (R : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
    (S : ScalarLinearitySource T.ring (affineProperProjection D T))
    (U : RestrictionModel (perfectIntoQCoh O L J R S))
    (Q : CofibrantReplacement (qcohDGCategory O L J R S))
    (P : ∀ x : Q.category, ModuleReplacement ((augmentedRestrictedYoneda O L J R S U Q).obj x)) :
    YonedaReplacementDiagram O L J R S U Q := by
  let F := augmentedRestrictedYoneda O L J R S U Q
  let C := perfectDGCategory O L J R S
  have h : cofibrantModulesToRaw C = DGFullSubcategory.inclusion _ := by
    apply EnrichedFunctor.ext _ (fun X ↦ (DGFullSubcategory.inclusion_obj _ X).symm)
    intro X Y
    rw [DGFullSubcategory.inclusion_map]
    exact Category.id_comp _
  let Z : Resolved F (cofibrantModulesToRaw C) := by
    rw [h]
    exact resolve F P Q.cofibrant
  exact ⟨Z.functor, Z.augmentation, Z.trivial⟩

end MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels
