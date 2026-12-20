/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monad.LambdaCModel
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.Tactic

/-!
# Tests for λc-models

On the preorder category of propositions, which has all limits, the identity monad with the
identity strength and the implication `A → B` as `(TB)^A` is a λc-model: a proposition `X`
implies `A → B` exactly when the product of `X` and `A` implies `B`.
-/

namespace CategoryTheory.LambdaCModelTests

open Limits

-- The identity monad on the preorder category of propositions is a λc-model. Every hom type of
-- this category has at most one element, so the monad laws, the mono requirement and the
-- naturality of the exponential bijections hold automatically.
noncomputable example : LambdaCModel Prop where
  monad := Monad.id Prop
  strength A B := 𝟙 (A ⨯ B)
  isStrongMonad := ((IsStrongMonad Prop).2 (Monad.id Prop) (fun A B => 𝟙 (A ⨯ B))).2
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _⟩
  mono_unit _ := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  exp A B := A → B
  expEquiv A B X :=
    haveI : Subsingleton ((Kleisli.Adjunction.toKleisli (Monad.id Prop)).obj (X ⨯ A) ⟶
        (Kleisli.Adjunction.toKleisli (Monad.id Prop)).obj B) :=
      ⟨fun _ _ => Kleisli.hom_ext (Subsingleton.elim _ _)⟩
    equivOfSubsingletonOfSubsingleton
      (fun f =>
        have hf : (X ⨯ A) → B := leOfHom (f.of : X ⨯ A ⟶ B)
        homOfLE (show X → A → B from fun hx ha =>
          hf (leOfHom (prod.lift (homOfLE (show True → X from fun _ => hx))
            (homOfLE (show True → A from fun _ => ha)) : True ⟶ X ⨯ A) trivial)))
      (fun g =>
        have hg : X → A → B := leOfHom g
        have h1 : (X ⨯ A) → X := leOfHom (prod.fst : X ⨯ A ⟶ X)
        have h2 : (X ⨯ A) → A := leOfHom (prod.snd : X ⨯ A ⟶ A)
        ⟨(homOfLE (show (X ⨯ A) → B from fun p => hg (h1 p) (h2 p)) : X ⨯ A ⟶ B)⟩)
  expEquiv_naturality _ _ _ _ _ _ := Subsingleton.elim _ _

end CategoryTheory.LambdaCModelTests
