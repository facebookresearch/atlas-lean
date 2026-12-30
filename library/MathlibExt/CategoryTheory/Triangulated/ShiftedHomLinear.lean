/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Moving shifts between the source and the target of a morphism

Linear bijections between the morphisms `A⟦m⟧ ⟶ M` and `A ⟶ M⟦i⟧` with `m + i = 0` (`dn`), and
between the morphisms `A ⟶ M⟦i⟧` and `A⟦m⟧ ⟶ M⟦i + m⟧` (`up`).
-/

@[expose] public section

open CategoryTheory

namespace MathlibExt.CategoryTheory.Triangulated.ShiftedHomLinear

variable {k : Type*} [Ring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]

noncomputable section

-- Move a shift from the source to the target.
def dn {A M : C} {m i : ℤ} (h : m + i = 0) : (A⟦m⟧ ⟶ M) →ₗ[k] (A ⟶ M⟦i⟧) where
  toFun e := (shiftFunctorCompIsoId C m i h).inv.app A ≫ e⟦i⟧'
  map_add' e e' := by rw [Functor.map_add, Preadditive.comp_add]
  map_smul' c e := by rw [Functor.map_smul, Linear.comp_smul]; rfl

lemma dn_apply {A M : C} {m i : ℤ} (h : m + i = 0) (e : A⟦m⟧ ⟶ M) :
    dn (k := k) h e = (shiftFunctorCompIsoId C m i h).inv.app A ≫ e⟦i⟧' := rfl

lemma dn_injective {A M : C} {m i : ℤ} (h : m + i = 0) :
    Function.Injective (dn (k := k) (A := A) (M := M) h) := by
  intro e e' he
  rw [dn_apply, dn_apply] at he
  exact (shiftFunctor C i).map_injective ((cancel_epi _).1 he)

lemma dn_surjective {A M : C} {m i : ℤ} (h : m + i = 0) :
    Function.Surjective (dn (k := k) (A := A) (M := M) h) := by
  intro b
  obtain ⟨e, he⟩ := (shiftFunctor C i).map_surjective
    ((shiftFunctorCompIsoId C m i h).hom.app A ≫ b)
  exact ⟨e, by rw [dn_apply, he, Iso.inv_hom_id_app_assoc]⟩

lemma dn_comp {A M N : C} {m i : ℤ} (h : m + i = 0) (e : A⟦m⟧ ⟶ M) (g : M ⟶ N) :
    dn (k := k) h (e ≫ g) = dn (k := k) h e ≫ g⟦i⟧' := by
  rw [dn_apply, dn_apply, Functor.map_comp, Category.assoc]

-- Shift the source and the target.
def up {A M : C} {m i n : ℤ} (h : i + m = n) : (A ⟶ M⟦i⟧) →ₗ[k] (A⟦m⟧ ⟶ M⟦n⟧) where
  toFun g := g⟦m⟧' ≫ (shiftFunctorAdd' C i m n h).inv.app M
  map_add' e e' := by rw [Functor.map_add, Preadditive.add_comp]
  map_smul' c e := by rw [Functor.map_smul, Linear.smul_comp]; rfl

lemma up_apply {A M : C} {m i n : ℤ} (h : i + m = n) (g : A ⟶ M⟦i⟧) :
    up (k := k) h g = g⟦m⟧' ≫ (shiftFunctorAdd' C i m n h).inv.app M := rfl

lemma up_injective {A M : C} {m i n : ℤ} (h : i + m = n) :
    Function.Injective (up (k := k) (A := A) (M := M) h) := by
  intro e e' he
  rw [up_apply, up_apply] at he
  exact (shiftFunctor C m).map_injective ((cancel_mono _).1 he)

lemma up_surjective {A M : C} {m i n : ℤ} (h : i + m = n) :
    Function.Surjective (up (k := k) (A := A) (M := M) h) := by
  intro b
  obtain ⟨e, he⟩ := (shiftFunctor C m).map_surjective
    (b ≫ (shiftFunctorAdd' C i m n h).hom.app M)
  exact ⟨e, by rw [up_apply, he, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]⟩

end

end MathlibExt.CategoryTheory.Triangulated.ShiftedHomLinear
