/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.TuringMachine.BinaryBlockClock
import Mathlib.Data.Fintype.Fin

/-! # A five-symbol, one-work-tape block simulation -/

open Turing Turing.BlockClock

-- Save the first input bit using nonblank work symbols, leave the block, then return to it
-- after testing the untouched neighbouring cell. An empty input is handled by the blank port.
private def probe : Machine 1 (Fin 5) (Fin 3) where
  start := 0
  table q i o := if q = 0 then
      (.inl 1, some .right, fun _ => (if i = some true then 4 else 2, some .right))
    else if q = 1 then
      (if o 0 = 0 then .inl 2 else .inr false, none, fun _ => (3, some .left))
    else (.inr (o 0 == 4), none, fun j => (o j, none))

example : ∃ (S : Type) (_ : Finite S) (N : Machine 1 Bool S),
    N.status [true, false] 42 = .inr true ∧ N.status [] 42 = .inr false ∧
    N.status [false, true] 42 = .inr false := by
  obtain ⟨S, hS, N, hN⟩ := binary_simulation probe
  refine ⟨S, hS, N, (hN _ 3 _).mpr ?_, (hN _ 3 _).mpr ?_, (hN _ 3 _).mpr ?_⟩ <;> rfl
