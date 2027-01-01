/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Machines.EncodedCellularAcceptor

/-! # Tests for encoded cellular automata -/

namespace Cslib.Computability.EncodedCellularAcceptorTest

open Cslib.Computability CellularAcceptor EncodedCellularAcceptor

-- Received symbols: `#` is `0`, no message is `1`, the message `b` is `b + 2`.
example : lineSymbolCode .boundary = 0 := rfl
example : lineSymbolCode (.msg ⊥) = 1 := rfl
example : lineSymbolCode (.msg (5 : ℕ)) = 7 := rfl

/-- A code with states `0, 1, 2`: state `2` accepts, state `1` is listed as an input state, state
`1` sends `4` to its left (the second pair for `1` is ignored), and a cell in state `0` that
receives `#` from both sides takes the state `5 mod 3 = 2`. -/
private def code : EncodedCellularAcceptor where
  lastState := 2
  accept := [2]
  input := [1]
  left := [(1, 4), (1, 9)]
  right := []
  delta := [((0, 0, 0), 5)]

private abbrev M := code.toCellularAcceptor

-- The state `0` is always an input state; `1` is listed, `2` is not.
example : (0 : Fin 3) ∈ M.input := Or.inl rfl
example : (1 : Fin 3) ∈ M.input := Or.inr (show (1 : Fin 3).val ∈ [1] from List.mem_singleton.2 rfl)
example : (2 : Fin 3) ∉ M.input :=
  show ¬((2 : Fin 3) = 0 ∨ (2 : Fin 3).val ∈ [1]) by decide

-- Accepting states.
example : (2 : Fin 3) ∈ M.accept := show (2 : Fin 3).val ∈ [2] from List.mem_singleton.2 rfl
example : (1 : Fin 3) ∉ M.accept := show (1 : Fin 3).val ∉ [2] by decide

-- The first pair for a state applies; a state without a pair sends nothing.
example : M.bl 1 = ((4 : ℕ) : WithBot ℕ) := rfl
example : M.bl 0 = ⊥ := rfl
example : M.br 1 = ⊥ := rfl

-- A target is read modulo the number of states; without a matching entry the state stays.
example : M.δ .boundary 0 .boundary = 2 := rfl
example : M.δ (.msg ⊥) 0 .boundary = 0 := rfl
example : M.δ .boundary 1 .boundary = 1 := rfl

-- The codes are inputs of computable functions.
example : Primcodable EncodedCellularAcceptor := inferInstance

end Cslib.Computability.EncodedCellularAcceptorTest
