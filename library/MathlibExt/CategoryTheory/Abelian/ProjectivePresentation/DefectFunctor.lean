/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.LiftIndependence

/-!
# The actual coefficient defect functor of projective presentations

Choose a native projective presentation of each original object. Its
mapped kernel-inclusion kernel is functorial: projectivity supplies the
actual lift of every object map, and lift independence supplies the
identity and composition laws. No chosen-presentation agreement or
functoriality of the projective objects is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe uC vC uD vD

namespace CategoryTheory.ProjectivePresentation

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : ∀ X : C, ProjectivePresentation X) (F : C ⥤ D) [F.Additive]

/-- The native kernels of the actual mapped presentation inclusions form a functor. -/
def coefficientDefectFunctor : C ⥤ D where
  obj X := kernel (F.map (kernel.ι (P X).f))
  map {X Y} f := leftDefectMap F (presentationRowMap (P X) (P Y) f)
  map_id X := by
    calc
      _ = leftDefectMap F (𝟙 (ShortComplex.kernelSequence (P X).f)) :=
        leftDefectMap_eq_of_base_eq (presentationRowMap (P X) (P X) (𝟙 X))
          (𝟙 (ShortComplex.kernelSequence (P X).f)) (by rfl) F
      _ = _ := leftDefectMap_id F
  map_comp {X Y Z} f g := by
    rw [← leftDefectMap_comp]
    exact leftDefectMap_eq_of_base_eq (presentationRowMap (P X) (P Z) (f ≫ g))
      (presentationRowMap (P X) (P Y) f ≫ presentationRowMap (P Y) (P Z) g)
      (by rfl) F

/-- The functor object is the actual native mapped-inclusion kernel. -/
@[simp]
lemma coefficientDefectFunctor_obj (X : C) :
    (coefficientDefectFunctor P F).obj X = kernel (F.map (kernel.ι (P X).f)) := rfl

/-- The chosen lift induces the actual functor map, without changing its native kernel data. -/
@[simp]
lemma coefficientDefectFunctor_map {X Y : C} (f : X ⟶ Y) :
    (coefficientDefectFunctor P F).map f =
      leftDefectMap F (presentationRowMap (P X) (P Y) f) := rfl

/-- Every functor map retains the mapped original relation component. -/
@[reassoc (attr := simp)]
lemma coefficientDefectFunctor_map_inclusion {X Y : C} (f : X ⟶ Y) :
    (coefficientDefectFunctor P F).map f ≫ kernel.ι (F.map (kernel.ι (P Y).f)) =
      kernel.ι (F.map (kernel.ι (P X).f)) ≫ F.map (presentationRelationMap (P X) (P Y) f) :=
  leftDefectMap_inclusion F _

/-- Any actual row lift of the same original object map computes the same functor map. -/
lemma coefficientDefectFunctor_map_eq_of_row_lift {X Y : C} (f : X ⟶ Y)
    (α : ShortComplex.kernelSequence (P X).f ⟶ ShortComplex.kernelSequence (P Y).f)
    (hα : α.τ₃ = f) :
    (coefficientDefectFunctor P F).map f = leftDefectMap F α :=
  leftDefectMap_eq_of_base_eq (presentationRowMap (P X) (P Y) f) α hα.symm F

/-- An actual identity-base row lift gives the identity on the native defect object. -/
lemma leftDefectMap_identity_base (X : C)
    (α : ShortComplex.kernelSequence (P X).f ⟶ ShortComplex.kernelSequence (P X).f)
    (hα : α.τ₃ = 𝟙 X) :
    leftDefectMap F α = 𝟙 ((coefficientDefectFunctor P F).obj X) := by
  rw [← coefficientDefectFunctor_map_eq_of_row_lift P F (𝟙 X) α hα, Functor.map_id]

end CategoryTheory.ProjectivePresentation
