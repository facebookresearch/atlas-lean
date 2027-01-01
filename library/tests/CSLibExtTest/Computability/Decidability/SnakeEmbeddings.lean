/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.SnakeEmbeddings

/-! # Tests for the signed action of an invertible-reversible transducer -/

namespace Cslib.Automata

private def machine : InvertibleReversibleTransducer (Fin 3) Unit (Fin 3) where
  start := 0
  transition _ := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  output q := ⟨fun _ => q, fun _ _ _ => Subsingleton.elim _ _⟩

example : machine.transduce [] = [] := rfl

-- From state zero the positive successor is two, but the inverse predecessor is one.
example : machine.toSignedMealy.step 0 ((), true) = (2, (0, true)) := by decide

example : machine.toSignedMealy.step 0 ((), false) = (1, (1, false)) := by decide

-- The inverse letter emits the inverse of the output at its predecessor, not its source.
example : machine.transduce [((), true), ((), false), ((), false)] =
    [(0, true), (0, false), (1, false)] := by decide

end Cslib.Automata

open Cslib.Automata Cslib.Decidability

example {G : Type*} [Group G] (S : Set G) [Finite S]
    (hS : Subgroup.closure S = ⊤) : IsSnakeEmbedding S S (id : G → G) := by
  let M : InvertibleReversibleTransducer (Fin 1) S S :=
    ⟨0, fun _ => Equiv.refl _, fun _ => Function.Embedding.refl _⟩
  have hM (w : List (S × Bool)) : M.transduce w = w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      obtain ⟨s, b⟩ := a
      cases b
      · exact congrArg (List.cons (s, false)) ih
      · exact congrArg (List.cons (s, true)) ih
  refine ⟨hS, hS, 1, M, ?_, ?_⟩
  · intro w
    rw [hM]
    rfl
  · intro w w'
    rw [hM, hM]
