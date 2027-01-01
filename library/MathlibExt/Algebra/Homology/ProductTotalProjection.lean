/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Projections from product total complexes

The native total of a bicomplex in the opposite category gives a product total
after applying `unop`. Its projections and lift are dual to the native inclusions
and descent. The projected differential keeps both signed summands.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C]
  {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K : HomologicalComplex₂ Cᵒᵖ c₁ c₂) (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- The product-total projection at a bidegree on the specified total diagonal. -/
def πProductTotal (i₁ : I₁) (i₂ : I₂) (n : I₁₂)
    (hn : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n) :
    ((K.total c₁₂).unop).X n ⟶ Opposite.unop ((K.X i₁).X i₂) :=
  (K.ιTotal c₁₂ i₁ i₂ n hn).unop

/-- The product-total universal map with the given projections. -/
def liftProductTotal {A : C} {n : I₁₂}
    (f : ∀ i₁ i₂, ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n →
      (A ⟶ Opposite.unop ((K.X i₁).X i₂))) :
    A ⟶ ((K.total c₁₂).unop).X n :=
  (K.totalDesc (c₁₂ := c₁₂) fun i₁ i₂ hn => (f i₁ i₂ hn).op).unop

/-- Projecting the map defined by the product universal property gives its prescribed component. -/
@[reassoc (attr := simp)]
lemma liftProductTotal_π {A : C} {n : I₁₂}
    (f : ∀ i₁ i₂, ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n →
      (A ⟶ Opposite.unop ((K.X i₁).X i₂)))
    (i₁ : I₁) (i₂ : I₂) (hn : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n) :
    K.liftProductTotal c₁₂ f ≫ K.πProductTotal c₁₂ i₁ i₂ n hn = f i₁ i₂ hn := by
  exact congrArg Quiver.Hom.unop
    (K.ι_totalDesc (c₁₂ := c₁₂) (fun j₁ j₂ h => (f j₁ j₂ h).op) i₁ i₂ hn)

/-- Maps into the product total agree if they agree after every projection. -/
lemma productTotal_hom_ext {A : C} {n : I₁₂} {f g : A ⟶ ((K.total c₁₂).unop).X n}
    (h : ∀ i₁ i₂ (hn : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n),
      f ≫ K.πProductTotal c₁₂ i₁ i₂ n hn = g ≫ K.πProductTotal c₁₂ i₁ i₂ n hn) :
    f = g := by
  apply Quiver.Hom.op_inj
  apply HomologicalComplex₂.total.hom_ext
  intro i₁ i₂ hn
  exact congrArg Quiver.Hom.op (h i₁ i₂ hn)

/-- The product-total differential projects to the sum of the two signed differentials. -/
lemma πProductTotal_comp_directions (i₁ : I₁) (i₂ : I₂) (n n' : I₁₂)
    (hn' : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n') :
    ((K.total c₁₂).unop).d n n' ≫ K.πProductTotal c₁₂ i₁ i₂ n' hn' =
      (K.d₁ c₁₂ i₁ i₂ n).unop + (K.d₂ c₁₂ i₁ i₂ n).unop := by
  have h : K.ιTotal c₁₂ i₁ i₂ n' hn' ≫ (K.total c₁₂).d n' n =
      K.d₁ c₁₂ i₁ i₂ n + K.d₂ c₁₂ i₁ i₂ n := by
    change K.ιTotal c₁₂ i₁ i₂ n' hn' ≫ (K.D₁ c₁₂ n' n + K.D₂ c₁₂ n' n) = _
    rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂]
  exact congrArg Quiver.Hom.unop h

end HomologicalComplex₂
