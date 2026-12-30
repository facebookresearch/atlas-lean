/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.BarDualCounitPrecomposition

/-!
# The augmented dual counit on representable Hom complexes
-/

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGCalabiYauMapModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

example (k : Type u) [Field k] (A B : DGCat k) (f : A ⟶ B)
    (T : EnvelopingMap f) (R : RestrictionModel T.functor) (L : ExtensionModel T.functor R)
    (DA : EnvelopingModuleModel (diagonal A)) (DB : EnvelopingModuleModel (diagonal B))
    (FA : FreeDiagonalSystem A) (FB : FreeDiagonalSystem B)
    (PA : BarDiagonalModel DA FA) (PB : BarDiagonalModel DB FB)
    (F : BarRestrictionMapModel f T R PA PB) (c : BarCounitModel L F)
    (IB : InverseDualModel PB) (J : ModuleLeftDualModel B (pushedDiagonal L PA))
    (x : B) (y : Bᵒᵖ) :
    moduleComponent
        ((dg_dual_counit k A B f T R L DA DB FA FB PA PB F c IB J).map ≫
          J.replacement.augmentation) (moduleIndex B B x y) ≫ (J.valueIso x y).hom =
      moduleComponent IB.replacement.augmentation (moduleIndex B B x y) ≫
        (IB.valueIso x y).hom ≫
        homPrecompose c.map ((dgYoneda k (C := enveloping B B)).obj (op y.unop, x)) := by
  rw [moduleComponent_comp]
  ext1 r
  simp only [HomologicalComplex.comp_f, Category.assoc]
  exact (dg_dual_counit k A B f T R L DA DB FA FB PA PB F c IB J).normalized x y r
