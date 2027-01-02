/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.TuringMachine.HalfTapeValue

/-!
# Numerical half-tapes: blank padding, digit order and head motion

Test the move equations on zero-padded tapes over `Fin p` for positive `p`.
-/

open Turing

namespace HalfTapeValueTest

example : (ListBlank.mk ([] : List (Fin 2))).radixValue = 0 := rfl

example : (ListBlank.mk ([0, 0] : List (Fin 1))).radixValue = 0 := rfl

example : (ListBlank.mk ([2, 0, 1, 0] : List (Fin 3))).radixValue = 11 := rfl

example : ListBlank.mk ([1, 0, 1, 0] : List (Fin 2)) = ListBlank.mk [1, 0, 1] :=
  ListBlank.radixValue_injective rfl

-- Scanning one, with left value six and right value three.
private def tape : Tape (Fin 2) := ⟨1, ListBlank.mk [0, 1, 1], ListBlank.mk [1, 1]⟩

example : (tape.move .left).head = 0 ∧ (tape.move .left).left.radixValue = 3 ∧
    (tape.move .left).right.radixValue = 7 := ⟨rfl, rfl, rfl⟩

example : (tape.move .right).head = 1 ∧ (tape.move .right).left.radixValue = 13 ∧
    (tape.move .right).right.radixValue = 1 := ⟨rfl, rfl, rfl⟩

variable {p : ℕ} [hp : NeZero p] (t : Tape (Fin p))

example : (t.move .left).head.val = t.left.radixValue % p ∧
    (t.move .left).left.radixValue = t.left.radixValue / p ∧
    (t.move .left).right.radixValue = t.head.val + p * t.right.radixValue :=
  ⟨t.left.head_val_eq_radixValue_mod, t.left.radixValue_tail, t.right.radixValue_cons t.head⟩

example : (t.move .right).head.val = t.right.radixValue % p ∧
    (t.move .right).left.radixValue = t.head.val + p * t.left.radixValue ∧
    (t.move .right).right.radixValue = t.right.radixValue / p :=
  ⟨t.right.head_val_eq_radixValue_mod, t.left.radixValue_cons t.head, t.right.radixValue_tail⟩

end HalfTapeValueTest
