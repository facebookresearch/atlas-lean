/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGDiagramBarReplacement

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BarTotal

universe u

variable {k : Type u} [Field k] {C : DGCat k} {J : Type u} [Category.{u} J]
variable (D : J ⥤ RightModule k C) {i j : J}

example (a : i ⟶ j) :
    dgComp k (cell D 0 j ⟨ComposableArrows.mk₀ i, a⟩) (moduleCycle ((augmentation D).app j)) rfl =
      moduleCycle (D.map a) := augmentation_zero D _

-- Degenerate edges are included but have zero augmentation.
example (j : J) :
    dgComp k (cell D 1 j ⟨ComposableArrows.mk₁ (𝟙 j), 𝟙 j⟩)
      (moduleCycle ((augmentation D).app j)) (add_zero _) = 0 := augmentation_positive D _

example (j : J) (x : Cᵒᵖ) (r : ℤ) :
    Function.Surjective ((moduleComponent ((augmentation D).app j) x).f r) :=
  (augmentation_trivial D j x).2 r

example (pointwise : ∀ j, IsCofibrantModule (D.obj j)) {U V : J ⥤ RightModule k C}
    (π : U ⟶ V) (hπ : ∀ j, IsModuleTrivialFibration (π.app j)) (f : diagram D ⟶ V) :
    ∃ g : diagram D ⟶ U, g ≫ π = f := projective D pointwise U V π hπ f

open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

noncomputable example (pointwise : ∀ j, IsCofibrantModule (D.obj j)) :
    BarProjectiveDiagramReplacement D :=
  dg_module_bar_diagram_replacement k C J D pointwise
