/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGDiagramBarTotal

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels
open MathlibExt.CategoryTheory.DGModuleBarDiagramModels.BarTotal

universe u

variable {k : Type u} [Field k] {C : DGCat k} {J : Type u} [Category.{u} J]
variable (D : J ⥤ RightModule k C) {i j : J}

-- An edge has two faces and negative internal differential, including for a loop.
example (c : BasedChain i 1 j) (x : Cᵒᵖ) (r : ℤ) :
    via D c x (r + 1) r rfl ≫ (total D j x).d r (r + 1) =
      -((coeff D i x).d (r + 1) (r + 1 + 1) ≫ via D c x (r + 1 + 1) (r + 1) rfl) +
        (via D (c.face 0) x (r + 1) (r + 1) (by omega) -
         via D (c.face 1) x (r + 1) (r + 1) (by omega)) := by
  rw [via_d_succ]
  simp [Fin.sum_univ_two, sub_eq_add_neg]
  rfl

example {Q : J ⥤ RightModule k C} (F : BarTotal.Cocone D Q) (c : BarChain J 2 j) :
    dgComp k (cell D 2 j c)
      (MathlibExt.CategoryTheory.DGModuleConeShiftModels.moduleCycle (F.assemble.app j))
      (add_zero _) = F.part 2 j c := F.cell_assemble c
