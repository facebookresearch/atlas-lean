/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer

/-!
# Change of exact return coefficients

A natural transformation between exact return functors changes the
source unit by whiskering. Native Ext naturality gives the corresponding
precomposition and postcomposition equation. The transformation can be
noninvertible and the source functor can be nonexact.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G H : D ⥤ C) [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (η : 𝟭 C ⟶ F ⋙ G) (τ : G ⟶ H)

/-- Changing the return functor changes the unit and the actual target composite. -/
lemma unitSourceExtTransfer_return_natTrans {X Y : C} {Z : D}
    (s : H.obj Z ⟶ Y) (n : ℕ) (a : Ext.{wD} (F.obj X) Z n) :
    unitSourceExtTransfer F G η (τ.app Z ≫ s) n a =
      unitSourceExtTransfer F H (η ≫ Functor.whiskerLeft F τ) s n a := by
  have h := congrArg
    (fun b : Ext.{wC} (G.obj (F.obj X)) (H.obj Z) n =>
      (mk₀ (η.app X)).comp (b.comp (mk₀ s) (add_zero n)) (zero_add n))
    (mapExactFunctor_comp_mk₀_natTransApp a τ)
  rw [comp_assoc_of_third_deg_zero, comp_assoc_of_third_deg_zero,
    mk₀_comp_mk₀, ← comp_assoc_of_second_deg_zero, mk₀_comp_mk₀] at h
  change ((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
      (mk₀ (τ.app Z ≫ s)) (add_zero n) =
    ((mk₀ (η.app X ≫ τ.app (F.obj X))).comp (a.mapExactFunctor H)
      (zero_add n)).comp (mk₀ s) (add_zero n)
  simpa only [comp_assoc_of_third_deg_zero] using h

/-- The additive transfer square commutes under the actual coefficient component. -/
lemma unitSourceExtTransfer_return_addHom {X : C} {Z : D} (n : ℕ) :
    ((mk₀ (τ.app Z)).postcomp X (add_zero n)).comp
        (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n) =
      unitSourceExtTransfer F H (η ≫ Functor.whiskerLeft F τ)
        (𝟙 (H.obj Z)) n := by
  ext a
  change (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n a).comp
      (mk₀ (τ.app Z)) (add_zero n) = _
  have hp : (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n a).comp
      (mk₀ (τ.app Z)) (add_zero n) =
      unitSourceExtTransfer F G η (τ.app Z) n a := by
    change (((mk₀ (η.app X)).comp (a.mapExactFunctor G) (zero_add n)).comp
        (mk₀ (𝟙 (G.obj Z))) (add_zero n)).comp (mk₀ (τ.app Z)) (add_zero n) = _
    rw [comp_mk₀_id]
    rfl
  rw [hp]
  simpa only [Category.comp_id] using
    unitSourceExtTransfer_return_natTrans F G H η τ (𝟙 (H.obj Z)) n a

/-- Two return coefficient changes agree with their composed natural transformation. -/
lemma unitSourceExtTransfer_return_comp
    (J : D ⥤ C) [J.Additive]
    [PreservesFiniteLimits J] [PreservesFiniteColimits J] (υ : H ⟶ J)
    {X Y : C} {Z : D} (s : J.obj Z ⟶ Y) (n : ℕ)
    (a : Ext.{wD} (F.obj X) Z n) :
    unitSourceExtTransfer F G η (τ.app Z ≫ υ.app Z ≫ s) n a =
      unitSourceExtTransfer F J (η ≫ Functor.whiskerLeft F (τ ≫ υ)) s n a := by
  rw [unitSourceExtTransfer_return_natTrans F G H η τ (υ.app Z ≫ s),
    unitSourceExtTransfer_return_natTrans F H J (η ≫ Functor.whiskerLeft F τ) υ s]
  simp only [Functor.whiskerLeft_comp, Category.assoc]

end CategoryTheory.Abelian.Ext
