/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransferDefect
public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtReturnCoefficientNaturality

/-!
# Return coefficients on the higher lift obstruction

A natural transformation between exact return functors sends a
transfer-image class to the transfer image for the actual whiskered unit.
The resulting quotient map commutes with coefficient morphisms. The
transformation may be noninvertible, and F remains arbitrary.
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

/-- Return coefficient naturality supplies the map on the actual quotient images. -/
def unitTransferDefectReturnMap (X : C) (Z : D) (n : ℕ) :
    UnitTransferDefect F G η X Z n →+
      UnitTransferDefect F H (η ≫ Functor.whiskerLeft F τ) X Z n :=
  QuotientAddGroup.map
    (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n).range
    (unitSourceExtTransfer F H (η ≫ Functor.whiskerLeft F τ) (𝟙 (H.obj Z)) n).range
    ((mk₀ (τ.app Z)).postcomp X (add_zero n)) (by
      rintro x ⟨a, rfl⟩
      change ∃ b : Ext.{wD} (F.obj X) Z n,
        unitSourceExtTransfer F H (η ≫ Functor.whiskerLeft F τ) (𝟙 (H.obj Z)) n b =
          (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n a).comp
            (mk₀ (τ.app Z)) (add_zero n)
      refine ⟨a, ?_⟩
      exact (congrArg (fun k => k a)
        (unitSourceExtTransfer_return_addHom F G H η τ n)).symm)

/-- The return quotient map reads the actual component of the natural transformation. -/
lemma unitTransferDefectReturnMap_mk (X : C) (Z : D) (n : ℕ)
    (x : Ext.{wC} X (G.obj Z) n) :
    unitTransferDefectReturnMap F G H η τ X Z n
        (x : UnitTransferDefect F G η X Z n) =
      (x.comp (mk₀ (τ.app Z)) (add_zero n) :
        UnitTransferDefect F H (η ≫ Functor.whiskerLeft F τ) X Z n) := rfl

/-- Original coefficient morphisms commute with the exact-return obstruction map. -/
lemma unitTransferDefectReturnMap_coefficient (X : C) {Z Z' : D}
    (f : Z ⟶ Z') (n : ℕ) :
    (unitTransferDefectCoefficientMap F H (η ≫ Functor.whiskerLeft F τ) f n).comp
        (unitTransferDefectReturnMap F G H η τ X Z n) =
      (unitTransferDefectReturnMap F G H η τ X Z' n).comp
        (unitTransferDefectCoefficientMap F G η f n) := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  simp only [AddMonoidHom.comp_apply, unitTransferDefectCoefficientMap_mk,
    unitTransferDefectReturnMap_mk, comp_assoc_of_second_deg_zero, mk₀_comp_mk₀]
  rw [τ.naturality f]

end CategoryTheory.Abelian.Ext
