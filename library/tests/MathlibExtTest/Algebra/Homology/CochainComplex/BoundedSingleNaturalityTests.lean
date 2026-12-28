/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.BoundedSingleNaturality

/-!
# Direct clients of the original bounded single-complex naturality square
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC vC uD vD uE vE

open CategoryTheory CategoryTheory.Limits
open CochainComplex.Bounded
open scoped ZeroObject

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
variable {E : Type uE} [Category.{vE} E] [HasZeroMorphisms E] [HasZeroObject E]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms] (G : D ⥤ E) [G.PreservesZeroMorphisms]

example (j : ℤ) (X : C) :
    (singleMapCochainComplexBounded F j).hom.app X ≫
      (singleMapCochainComplexBounded F j).inv.app X = 𝟙 _ :=
  (singleMapCochainComplexBounded F j).hom_inv_id_app X

example (j : ℤ) (X : C) :
    (singleMapCochainComplexBounded F j).inv.app X ≫
      (singleMapCochainComplexBounded F j).hom.app X = 𝟙 _ :=
  (singleMapCochainComplexBounded F j).inv_hom_id_app X

example (j : ℤ) {X Y : C} (f : X ⟶ Y) :
    (single C j ⋙ F.mapCochainComplexBounded).map f ≫
        (singleMapCochainComplexBounded F j).hom.app Y =
      (singleMapCochainComplexBounded F j).hom.app X ≫ (F ⋙ single D j).map f :=
  (singleMapCochainComplexBounded F j).hom.naturality f

example (X : C) :
    ((singleMapCochainComplexBounded F 0).hom.app X).hom.f 0 =
      F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (F.obj X)).inv := by
  simp

example (j : ℤ) (X : C) :
    ((singleMapCochainComplexBounded F j).hom.app X).hom.f (j - 1) = 0 ∧
      ((singleMapCochainComplexBounded F j).inv.app X).hom.f (j + 1) = 0 := by
  constructor
  · exact HomologicalComplex.singleMapHomologicalComplex_hom_app_ne F (.up ℤ) (by omega) X
  · exact HomologicalComplex.singleMapHomologicalComplex_inv_app_ne F (.up ℤ) (by omega) X

example (j : ℤ) (X : C) :
    ((singleMapCochainComplexBounded (F ⋙ G) j).inv.app X).hom =
      ((singleMapCochainComplexBounded G j).inv.app (F.obj X)).hom ≫
        (G.mapHomologicalComplex (.up ℤ)).map
          ((singleMapCochainComplexBounded F j).inv.app X).hom :=
  HomologicalComplex.singleMapHomologicalComplex_comp_inv_app F G (.up ℤ) j X

example (j : ℤ) :
    ((singleMapCochainComplexBounded F j).hom.app (0 : C)).hom.f j =
      F.map (HomologicalComplex.singleObjXSelf (.up ℤ) j (0 : C)).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) j (F.obj (0 : C))).inv := by
  simp

end
