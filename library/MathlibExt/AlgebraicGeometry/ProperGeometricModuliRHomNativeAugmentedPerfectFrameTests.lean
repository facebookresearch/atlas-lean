/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport

/-!
# Perfect tests from the degree-zero frame augmentation

Fix an affine test `B` of a proper-space family, with its étale source and chart data,
scalar-linearity data `SB` and cochain lift `UL`. Given a small perfect-test model `T` and
a DG frame `F` on its opposite category, there is an enriched functor from
`frameTestCategory UL F` to `geometricDG SB`. On objects and on cochains of every degree,
it agrees with the perfect realization of the lifted frame augmentation at `⦋0⦌`.

## References

For the moduli context: [B. Toën and M. Vaquié, *Moduli of objects in dg-categories*
(§3.5, arXiv:math/0503269v5)][toenVaquieModuliObjectsV5] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomModels
open MathlibExt.AlgebraicGeometry.ProperOrdinaryCoefficientTransport
open scoped Simplicial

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

-- Preserve the 118-character docstring of the wanted declaration.
set_option linter.style.longLine.maxLineLength 118 in
/-- Construct the original actual zero-frame perfect-test functor, fixing all objects and all homogeneous cochains. -/
@[nolint defsWithUnderscore]
def native_augmented_perfect_frame_tests : NativeFramePerfectTests O L J C D B SB UL T F := by
  -- Removing the double opposite leaves each Hom complex unchanged.
  let unop₂ : EnrichedFunctor (Cochains B.ring) T.categoryᵒᵖᵒᵖ T.category :=
    { obj := fun X => X.unop.unop
      map := fun _ _ => 𝟙 _
      map_id := fun _ => Category.comp_id _
      map_comp := fun X Y Z => by
        simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
        exact SymmetricCategory.symmetry_assoc _ _ _ }
  let aug : oppositeCategory (F.diagram.obj ⦋0⦌) ⟶ T.category :=
    (EnrichedFunctor.op (V := Cochains B.ring) (F.augmentation.app ⦋0⦌)).comp
      (Cochains B.ring) unop₂
  let realize := (liftSmallDGMap UL aug).comp (Cochains (LargeScalar B.ring)) T.realization
  exact
    { functor := realize.comp _ (DGFullSubcategory.inclusion (R := LargeScalar B.ring)
        (P := perfectProperty O L J C SB))
      object_eq := fun _ => DGFullSubcategory.inclusion_obj (LargeScalar B.ring) _
      hom_eq := fun r s n a => by
        erw [EnrichedFunctor.comp_dgMap]
        refine (DGFullSubcategory.inclusion_dgMap_heq (LargeScalar B.ring) _).trans ?_
        apply heq_of_eq
        erw [EnrichedFunctor.comp_dgMap]
        congr 1
        erw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply]
        rfl }

end WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
