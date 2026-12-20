/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.PointerMachine
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin

/-! # Tests for pointer machines -/

namespace CSLibExtTest.Computability.Machines.PointerMachine

open Cslib.Computability.Machines.PointerMachine

/-- Two pointer fields (`0` left, `1` right), one key field, two registers of each kind, natural
keys with blank `0`, addition and the comparison `≤`. -/
private abbrev sig : Signature where
  PtrField := Fin 2
  ScalarField := Unit
  PtrReg := Fin 2
  ScalarReg := Fin 2
  Scalar := ℕ
  blank := 0
  Op := Unit
  opArity _ := 2
  evalOp _ x := x 0 + x 1
  Pred := Unit
  predArity _ := 2
  evalPred _ x := decide (x 0 ≤ x 1)

private def start : Config sig where
  pc := 0
  ptrReg _ := none
  scalarReg _ := (3 : ℕ)
  size := 0
  ptrField _ _ := none
  scalarField _ _ := (0 : ℕ)
  cost := 0
  halted := false

/-- Allocate two records, link the first to the second through its left field, follow the
right field of the first (null), branch on that null pointer to instruction `6`, store the sum of
the scalar registers as the key of the second record, and halt. Instruction `5` is never
reached. -/
private def prog : List (Instr sig) :=
  [.alloc (0 : Fin 2), .alloc (1 : Fin 2), .storePtr (0 : Fin 2) (0 : Fin 2) (1 : Fin 2),
    .loadPtr (1 : Fin 2) (0 : Fin 2) (1 : Fin 2), .ifNull (1 : Fin 2) 6, .halt,
    .op (0 : Fin 2) () ![(0 : Fin 2), (1 : Fin 2)],
    .loadPtr (1 : Fin 2) (0 : Fin 2) (0 : Fin 2),
    .storeScalar (1 : Fin 2) () (0 : Fin 2), .halt]

-- The run halts after nine instructions, each costing one unit, and halting is a fixed point.
example : ((run prog 9 start).map fun c => (c.halted, c.cost, c.pc, c.size)) =
    some (true, 9, 9, 2) := by decide
example : ((run prog 20 start).map fun c => (c.halted, c.cost)) = some (true, 9) := by decide

-- The left field of record `0` points to record `1`, whose key is `3 + 3`.
example : ((run prog 9 start).map fun c => (c.ptrField 0 0, c.scalarField 1 ())) =
    some (some 1, (6 : ℕ)) := by decide

-- Equal pointers branch; a load through a null pointer fails.
example : ((run [.ifEq (0 : Fin 2) (1 : Fin 2) 2, .halt, .halt] 2 start).map
    fun c => (c.pc, c.cost)) = some (2, 2) := by decide
example : run [.loadPtr (0 : Fin 2) (1 : Fin 2) (0 : Fin 2), .halt] 1 start = none := by decide

-- A program counter outside the program fails.
example : run ([] : List (Instr sig)) 1 start = none := by decide

-- The comparison predicate branches when `3 ≤ 3`.
example : ((run [.ifPred () ![(0 : Fin 2), (1 : Fin 2)] 2, .halt, .halt] 1 start).map
    fun c => c.pc) = some 2 := by decide

-- `cost_step` at one step from the start.
example (c : Config sig) (h : step prog start = some c) : c.cost = 1 :=
  cost_step rfl h

end CSLibExtTest.Computability.Machines.PointerMachine
