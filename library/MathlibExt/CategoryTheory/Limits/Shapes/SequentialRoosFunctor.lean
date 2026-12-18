/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive product comparisons for sequential Roos maps

An additive functor preserving countable products sends the original
identity-minus-shift map to the difference of the mapped tower. The
comparison is the native product isomorphism and retains every original
product projection. No comparison isomorphism is supplied as a premise.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]
  [PreservesLimitsOfShape (Discrete ℕ) F]

/-- The native product comparison for the original objects of a tower. -/
def sequentialProductFunctorIso (A : ℕᵒᵖ ⥤ C) :
    F.obj (sequentialProduct A) ≅ sequentialProduct (A ⋙ F) :=
  PreservesProduct.iso F (fun n : ℕ => A.obj (op n))

/-- The native comparison retains the mapped original nth projection. -/
@[reassoc (attr := simp)]
theorem sequentialProductFunctorIso_hom_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialProductFunctorIso F A).hom ≫
        Pi.π (fun n : ℕ => F.obj (A.obj (op n))) n =
      F.map (Pi.π (fun n : ℕ => A.obj (op n)) n) := by
  simp only [sequentialProductFunctorIso, PreservesProduct.iso_hom,
    piComparison_comp_π]

/-- The inverse comparison reads an original mapped projection as the
corresponding mapped-tower product projection. -/
@[reassoc (attr := simp)]
theorem sequentialProductFunctorIso_inv_map_π (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialProductFunctorIso F A).inv ≫
        F.map (Pi.π (fun n : ℕ => A.obj (op n)) n) =
      Pi.π (fun n : ℕ => F.obj (A.obj (op n))) n := by
  rw [← sequentialProductFunctorIso_hom_π F A n,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The original difference commutes with the actual native product
comparison under an additive product-preserving functor. -/
theorem sequentialProductFunctorIso_difference (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialDifference A) ≫ (sequentialProductFunctorIso F A).hom =
      (sequentialProductFunctorIso F A).hom ≫ sequentialDifference (A ⋙ F) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialDifference_π,
    Preadditive.comp_sub, sequentialProductFunctorIso_hom_π,
    sequentialProductFunctorIso_hom_π_assoc, Functor.comp_map]
  rw [← F.map_comp, sequentialDifference_π, F.map_sub, F.map_comp]

/-- The native comparison is natural in arbitrary morphisms of the
original towers. -/
@[reassoc]
theorem sequentialProductFunctorIso_naturality
    {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    F.map (sequentialProductMap α) ≫ (sequentialProductFunctorIso F B).hom =
      (sequentialProductFunctorIso F A).hom ≫
        sequentialProductMap (Functor.whiskerRight α F) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialProductMap_π,
    sequentialProductFunctorIso_hom_π,
    sequentialProductFunctorIso_hom_π_assoc, Functor.whiskerRight_app]
  rw [← F.map_comp, sequentialProductMap_π, F.map_comp]

end CategoryTheory.Limits
