/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.KTheory.Waldhausen.K0.SplitUniversal

/-! # Clients of biproduct additivity and split Waldhausen K₀ -/

open CategoryTheory Limits WaldhausenKTheory

namespace SplitUniversalTest

universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  [WaldhausenCategoryWithoutGluing C] [HasBinaryBiproducts C]

example (X Y Z : C) :
    (K0.mk ((X ⊞ Y) ⊞ Z) : K0 C) = K0.mk X + K0.mk Y + K0.mk Z := by
  rw [K0.mk_biprod (X ⊞ Y) Z, K0.mk_biprod X Y]

private noncomputable def doubleClass : Skeleton C → K0 C :=
  Quotient.lift (fun X : C => K0.mk X + K0.mk X) (by
    intro X Y h
    obtain ⟨e⟩ := h
    rw [K0.mk_eq_of_iso e])

example
    (hweak : ∀ {X Y : C} (f : X ⟶ Y), IsWeakEquivalence f → Nonempty (X ≅ Y))
    (hsplit : ∀ {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z),
      IsCofibrationSequence i p →
        ∃ e : Y ≅ X ⊞ Z, i ≫ e.hom = biprod.inl ∧ e.hom ≫ biprod.snd = p) :
    ∃! F : K0 C →+ K0 C, ∀ X : C, F (K0.mk X) = K0.mk X + K0.mk X := by
  have hMiddle {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (h : IsCofibrationSequence i p) :
      Nonempty (Y ≅ X ⊞ Z) := by
    obtain ⟨e, _, _⟩ := hsplit i p h
    exact ⟨e⟩
  apply (K0.existsUnique_lift_iff_biprod hweak hMiddle (doubleClass (C := C))).2
  intro X Z
  change (K0.mk (X ⊞ Z) : K0 C) + K0.mk (X ⊞ Z) =
    (K0.mk X + K0.mk X) + (K0.mk Z + K0.mk Z)
  simp only [K0.mk_biprod]
  ac_rfl

end SplitUniversalTest
