/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.StrongMonad

/-!
# Tests for strong monads

Over any category with a terminal object and binary products:

* the identity monad with the identity strength `t A B = 𝟙 (A ⨯ B)` is a strong monad;
* conversely, the identity strength is the only strength of the identity monad: the monad unit
  law forces `t A B = 𝟙 (A ⨯ B)`.

Over a category with enough points, the identity strength is the only family of morphisms that
satisfies the point formula of `isStrongMonad_iff_unique_of_enoughPoints` for the identity monad,
and any two strengths of a monad are equal.
-/

@[expose] public section

namespace CategoryTheory.IsStrongMonadTests

open Limits

universe v u

variable (C : Type u) [Category.{v} C] [HasTerminal C] [HasBinaryProducts C]

-- The identity monad with the identity strength is strong.
example : (IsStrongMonad C).1 (Monad.id C) (fun A B => 𝟙 (A ⨯ B)) := by
  refine ((IsStrongMonad C).2 (Monad.id C) (fun A B => 𝟙 (A ⨯ B))).2
    ⟨fun f g => ?_, fun A => ?_, fun A B D => ?_, fun A B => ?_, fun A B => ?_⟩ <;>
    simp [Monad.id]
  -- The remaining goals hold up to the identity functor's definitional unfolding.
  · exact (prod.leftUnitor_hom A).symm
  · erw [prod.map_id_id, Category.comp_id]
  · exact prod.map_id_id

-- The monad unit law forces the identity strength on the identity monad.
example (t : ∀ A B : C, A ⨯ (Monad.id C).toFunctor.obj B ⟶ (Monad.id C).toFunctor.obj (A ⨯ B))
    (ht : (IsStrongMonad C).1 (Monad.id C) t) (A B : C) : t A B = 𝟙 (A ⨯ B) := by
  have h := (((IsStrongMonad C).2 (Monad.id C) t).1 ht).2.2.2.1 A B
  simp only [Monad.id, NatTrans.id_app, Functor.id_obj, prod.map_id_id] at h
  exact (Category.id_comp _).symm.trans h

-- With enough points, the identity strength is the only family with the point formula for the
-- identity monad.
example (hpoints : ∀ {A B : C} (f g : A ⟶ B), (∀ h : ⊤_ C ⟶ A, h ≫ f = h ≫ g) → f = g)
    (t : ∀ A B : C, A ⨯ (Monad.id C).toFunctor.obj B ⟶ (Monad.id C).toFunctor.obj (A ⨯ B))
    (ht : ∀ (A B : C) (a : ⊤_ C ⟶ A) (b : ⊤_ C ⟶ (Monad.id C).toFunctor.obj B),
      prod.lift a b ≫ t A B =
        b ≫ (Monad.id C).toFunctor.map (prod.lift (terminal.from B ≫ a) (𝟙 B))) :
    t = fun A B => 𝟙 (A ⨯ B) := by
  have hid : (IsStrongMonad C).1 (Monad.id C) (fun A B => 𝟙 (A ⨯ B)) := by
    refine ((IsStrongMonad C).2 (Monad.id C) (fun A B => 𝟙 (A ⨯ B))).2
      ⟨fun f g => ?_, fun A => ?_, fun A B D => ?_, fun A B => ?_, fun A B => ?_⟩ <;>
      simp [Monad.id]
    · exact (prod.leftUnitor_hom A).symm
    · erw [prod.map_id_id, Category.comp_id]
    · exact prod.map_id_id
  exact (((isStrongMonad_iff_unique_of_enoughPoints hpoints (Monad.id C)).1 _).1 hid).2 t ht

-- With enough points, any two strengths of a monad are equal.
example (hpoints : ∀ {A B : C} (f g : A ⟶ B), (∀ h : ⊤_ C ⟶ A, h ≫ f = h ≫ g) → f = g)
    (M : Monad C) (t t' : ∀ A B : C, A ⨯ M.toFunctor.obj B ⟶ M.toFunctor.obj (A ⨯ B))
    (ht : (IsStrongMonad C).1 M t) (ht' : (IsStrongMonad C).1 M t') : t = t' :=
  (isStrongMonad_iff_unique_of_enoughPoints hpoints M).2 t t' ht ht'

end CategoryTheory.IsStrongMonadTests
