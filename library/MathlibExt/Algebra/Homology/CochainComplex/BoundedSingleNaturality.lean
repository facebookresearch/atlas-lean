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

public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.Algebra.Homology.CochainComplex.BoundedSingle

/-!
# Naturality of the original bounded single-complex inclusion

The stock raw single-complex comparison lifts to the original bounded
full subcategory. Its hom and inverse have the raw maps of the stock
comparison, so Mathlib's lemmas on `HomologicalComplex.singleMapHomologicalComplex`
describe their components and the identity and composite cases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uC vC uD vD

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.Bounded

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- The stock single-complex comparison in the original bounded full subcategory. -/
def singleMapCochainComplexBounded (j : ℤ) :
    single C j ⋙ F.mapCochainComplexBounded ≅ F ⋙ single D j :=
  NatIso.ofComponents
    (fun X => (CochainComplex.bounded D).isoMk
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).app X))
    (fun f => by
      apply ObjectProperty.hom_ext
      exact (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).hom.naturality f)

/-- The whole raw hom is the existing single-complex comparison hom. -/
@[simp]
theorem singleMapCochainComplexBounded_hom_app_hom (j : ℤ) (X : C) :
    ((singleMapCochainComplexBounded F j).hom.app X).hom =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).hom.app X := rfl

/-- The whole raw inverse is the existing single-complex comparison inverse. -/
@[simp]
theorem singleMapCochainComplexBounded_inv_app_hom (j : ℤ) (X : C) :
    ((singleMapCochainComplexBounded F j).inv.app X).hom =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) j).inv.app X := rfl

omit [HasZeroObject D] in
/-- Mapping the original single preserves its literal support window `[j,j]`. -/
theorem singleMapCochainComplexBounded_source_isZero_X (j : ℤ) (X : C)
    (i : ℤ) (h : i ≠ j) :
    IsZero (((single C j ⋙ F.mapCochainComplexBounded).obj X).obj.X i) :=
  F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) j X i h)

end CochainComplex.Bounded

end
