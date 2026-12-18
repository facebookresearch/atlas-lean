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

end CategoryTheory.IsStrongMonadTests
