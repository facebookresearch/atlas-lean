/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.BoundedSingle

@[expose] public section
set_option autoImplicit false
noncomputable section

universe uE vE

open CategoryTheory CategoryTheory.Limits

namespace BoundedSingleTests

variable (E : Type uE) [Category.{vE} E] [HasZeroMorphisms E] [HasZeroObject E]

example (j : ℤ) :
    CochainComplex.Bounded.single E j ⋙ CochainComplex.Bounded.ι E =
      HomologicalComplex.single E (.up ℤ) j :=
  CochainComplex.Bounded.single_comp_ι E j

example : E ⥤ CochainComplex.Bounded E := CochainComplex.Bounded.single E 0

example (j : ℤ) {X Y : E} (f : X ⟶ Y) :
    ((CochainComplex.Bounded.single E j).map f).hom.f j =
      (HomologicalComplex.singleObjXSelf (.up ℤ) j X).hom ≫ f ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) j Y).inv :=
  HomologicalComplex.single_map_f_self (.up ℤ) j f

example (j : ℤ) :
    CochainComplex.Bounded.single E j ⋙ CochainComplex.Bounded.eval E j ≅ 𝟭 E :=
  HomologicalComplex.singleCompEvalIsoSelf E (.up ℤ) j

example (X : E) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((CochainComplex.Bounded.single E 0).obj X).obj.X i) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi

end BoundedSingleTests

end
