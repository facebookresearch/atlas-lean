/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ColimitModule

/-!
# Colimits in each fiber of a right DG module

If the coefficient module category has colimits of shape `J`, so does the category of right DG
modules. Evaluation at any object and cochain degree preserves those colimits.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels

namespace MathlibExt.CategoryTheory.DGModuleColimits

universe u v w
variable {k : Type u} [CommRing k] {C : DGCat k} {J : Type v} [Category.{w} J]
    [HasColimitsOfShape J (ModuleCat.{u} k)]

/-- Right DG modules have all colimits of shapes admitted by the coefficient modules. -/
instance hasColimits : HasColimitsOfShape J (RightModule k C) where
  has_colimit D := ⟨⟨⟨cocone D, isColimit D⟩⟩⟩

/-- Evaluation at a fixed object and degree preserves the colimit. -/
instance preservesFiberColimits (x : Cᵒᵖ) (n : ℤ) :
    PreservesColimitsOfShape J
      (moduleEvaluationFunctor (k := k) x ⋙ HomologicalComplex.eval _ _ n) := by
  constructor
  intro D
  apply preservesColimit_of_preserves_colimit_cocone (isColimit D)
  refine IsColimit.ofIsoColimit (colimit.isColimit (fiber D x n)) (Cocone.ext (Iso.refl _) ?_)
  intro t
  exact (Category.comp_id _).trans (insert_f D t x n).symm

end MathlibExt.CategoryTheory.DGModuleColimits
