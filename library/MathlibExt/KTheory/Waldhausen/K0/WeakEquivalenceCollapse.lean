/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.KTheory.Waldhausen.K0.Basic

/-! # Vanishing of Waldhausen `K₀` from weak-equivalence zigzags -/

public section

open CategoryTheory Limits ZeroObject

universe v u

namespace WaldhausenKTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [WaldhausenCategoryWithoutGluing C]

/-- If every object is connected by a zigzag of weak equivalences to a fixed zero object `Z`,
then every element of the Waldhausen `K₀` group is zero. -/
lemma K0.eq_zero_of_weakEquivalence_zigzags {Z : C} (hZ : IsZero Z)
    (h : ∀ X : C, Relation.EqvGen (fun X Y : C => ∃ f : X ⟶ Y, IsWeakEquivalence f) X Z)
    (a : K0 C) : a = 0 := by
  have sameClass {X Y : C}
      (hXY : Relation.EqvGen (fun X Y : C => ∃ f : X ⟶ Y, IsWeakEquivalence f) X Y) :
      (K0.mk X : K0 C) = K0.mk Y := by
    induction hXY with
    | rel _ _ hstep =>
      obtain ⟨f, hf⟩ := hstep
      exact K0.mk_eq_of_weakEquivalence f hf
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihXY ihYZ => exact ihXY.trans ihYZ
  have hid : AddMonoidHom.id (K0 C) = 0 := K0.hom_ext fun X => by
    change (K0.mk X : K0 C) = 0
    exact (sameClass (h X)).trans
      ((K0.mk_eq_of_iso (hZ.iso (isZero_zero C))).trans K0.mk_zero)
  exact DFunLike.congr_fun hid a

end WaldhausenKTheory
