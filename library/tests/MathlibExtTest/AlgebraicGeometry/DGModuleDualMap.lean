/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGModuleDualMap

/-! The dual of the identity preserves the augmentation of the chosen replacement. -/

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (M : DGDerivedModules k (enveloping C C))
    (D : ModuleLeftDualModel C M) (x : C) (y : Cᵒᵖ) :
    moduleComponent ((dg_module_dual_map k C M M (𝟙 M.obj) D D).map ≫ D.replacement.augmentation)
        (moduleIndex C C x y) =
      moduleComponent D.replacement.augmentation (moduleIndex C C x y) := by
  have hunit : moduleUnitMap (𝟙 M.obj) = eId (Cochains k) M.obj := by
    unfold moduleUnitMap
    have h : dgClosedHomOf k (moduleCycle (𝟙 M.obj))
        (DGFunctor.homEquivDGCycles k M.obj M.obj (𝟙 M.obj)).property =
        𝟙 (ForgetEnrichment.of (Cochains k) M.obj) := by
      apply dgClosedHom_injective k
      erw [dgClosedHom_dgClosedHomOf, dgClosedHom_id]
      exact DGFunctor.homEquivDGCycles_id k (F := M.obj)
    rw [h]
    exact ForgetEnrichment.homTo_id (Cochains k) (ForgetEnrichment.of (Cochains k) M.obj)
  ext1 r
  rw [moduleComponent_comp, HomologicalComplex.comp_f, ← cancel_mono ((D.valueIso x y).hom.f r),
    Category.assoc, (dg_module_dual_map k C M M (𝟙 M.obj) D D).normalized]
  erw [homPrecompose, hunit, MonoidalCategory.tensorHom_id, e_id_comp,
    HomologicalComplex.id_f, Category.comp_id]
  rfl
