/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperGeometricModuliRHomNativeAugmentedPerfectFrameTests

/-!
# Tests for the augmented perfect-frame functor

Fix an affine test of a proper-space family with its étale, scalar-linearity and cochain-lift
data, a small perfect-test model and a DG frame on its opposite category. The first example
identifies the object over `r` as the geometric object realizing its lifted augmentation.
For a degree-`n` cochain from `r` to `s`, the second checks that the action from `op s` to
`op r` agrees with the realization of the lifted augmented cochain.
-/

namespace MathlibExtTest.AlgebraicGeometry

open _root_.CategoryTheory _root_.Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open WantedExt.AlgebraicGeometry.ProperGeometricModuliRHomWanted
open scoped Simplicial

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
  (SB : ScalarLinearitySource B.ring (affineProperProjection D B)) (UL : CochainLiftModel B.ring)
  (T : SmallPerfectTestModel O L J C SB UL) (F : DGFrame B.ring (oppositeCategory T.category))

example (r : F.diagram.obj ⦋0⦌) :
    (native_augmented_perfect_frame_tests O L J C D B SB UL T F).functor.obj (ULift.up (op r)) =
      (T.realization.obj (ULift.up (((F.augmentation.app ⦋0⦌).obj r).unop))).obj :=
  (native_augmented_perfect_frame_tests O L J C D B SB UL T F).object_eq r

example (r s : F.diagram.obj ⦋0⦌) (n : ℤ) (a : DGHom B.ring n r s) :
    HEq ((native_augmented_perfect_frame_tests O L J C D B SB UL T F).functor.dgMap n
      (X := ULift.up (op s)) (Y := ULift.up (op r)) (ULift.up a))
      (T.realization.dgMap n (X := ULift.up (((F.augmentation.app ⦋0⦌).obj s).unop))
        (Y := ULift.up (((F.augmentation.app ⦋0⦌).obj r).unop))
        (ULift.up ((F.augmentation.app ⦋0⦌).dgMap n a))) :=
  (native_augmented_perfect_frame_tests O L J C D B SB UL T F).hom_eq r s n a

end MathlibExtTest.AlgebraicGeometry
