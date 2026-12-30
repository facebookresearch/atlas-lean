/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGSplitProjectionDual

/-!
# Test for the dual of a split projection
-/

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open MathlibExt.CategoryTheory.DGMoritaCospanModels
open MathlibExt.CategoryTheory.DGRelativeCalabiYauModels
open MathlibExt.CategoryTheory.DGRelativeCYDiagramLedger
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.CategoryTheory.DGSplitProjectionDual

universe u
variable {k : Type u} [Field k]

-- The second projection itself is unsigned. The square inserts its sign later.
example {A B X : DGCat k} {S : NegativeTraceSystem k}
    {P : DGCoproductModel A B} {f : A ⟶ X} {g : B ⟶ X} {U : CoproductFunctorModel P f g}
    {DA : CYCategoryData S A} {DB : CYCategoryData S B}
    {DP : CYCategoryData S P.category} {DX : CYCategoryData S X}
    {E : RelativeCYContext S f DA DX} {F : RelativeCYContext S g DB DX}
    {EF : RelativeCYContext S U.functor DP DX}
    (K : CoproductSplitContext P f g U DA DB DP DX E F EF) :
    ∃ b : F.dualPush.replacement.module ⟶ EF.dualPush.replacement.module,
      ∀ (x : X) (y : Xᵒᵖ) (r : ℤ),
        (moduleComponent b (moduleIndex X X x y)).f r ≫
          (moduleComponent EF.dualPush.replacement.augmentation (moduleIndex X X x y)).f r ≫
          (EF.dualPush.valueIso x y).hom.f r =
        (moduleComponent F.dualPush.replacement.augmentation (moduleIndex X X x y)).f r ≫
          (F.dualPush.valueIso x y).hom.f r ≫
          (homPrecompose K.projectionB
            ((dgYoneda k (C := enveloping X X)).obj (op y.unop, x))).f r := by
  obtain ⟨d⟩ := (exists_dual_projections K).2
  exact ⟨d.map, d.normalized⟩
