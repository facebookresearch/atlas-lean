/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Cancellation of a complete comparison through a chosen counit

Insert the supplied counit, undo a whole comparison, and then apply its
forward copy before an arbitrary Iso. The comparison and its inverse
cancel, and naturality moves the same counit across the entire final Iso.
The identity is valid in a weak bicategory and retains the supplied
counit. No triangle law or equality of 1-cells is assumed.
-/

section

namespace CategoryTheory.Bicategory

open Category Bicategory

universe u v w

variable {B : Type u} [Bicategory.{w, v} B]

/-- Inserting the given counit, undoing a whole comparison, and applying its
forward copy before the entire Iso cancels to that original Iso. -/
theorem counit_seam_cancel {a b c d : B}
    (p : a ⟶ b) (q : b ⟶ a) (ε : q ≫ p ≅ 𝟙 b)
    {L : b ⟶ c} {U : a ⟶ c} (Ω : U ≅ p ≫ L)
    (t : c ⟶ d) {V : b ⟶ d} (K : L ≫ t ≅ V) :
    whiskerRightIso
        ((λ_ L).symm ≪≫ whiskerRightIso ε.symm L ≪≫
          α_ q p L ≪≫ whiskerLeftIso q Ω.symm) t ≪≫
      α_ q U t ≪≫
      whiskerLeftIso q
        (whiskerRightIso Ω t ≪≫ α_ p L t ≪≫ whiskerLeftIso p K) ≪≫
      (α_ q p V).symm ≪≫ whiskerRightIso ε V ≪≫ λ_ V = K := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_middle_assoc q Ω.inv t]
  rw [← whiskerLeft_comp_assoc]
  rw [inv_hom_whiskerRight, whiskerLeft_id, Category.id_comp]
  rw [pentagon_assoc q p L t]
  rw [associator_inv_naturality_right_assoc q p K.hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [associator_naturality_left_assoc ε.inv L t]
  rw [← whisker_exchange_assoc ε.inv K.hom]
  simp only [inv_hom_whiskerRight_assoc]
  rw [leftUnitor_naturality K.hom]
  simp only [leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Bicategory
