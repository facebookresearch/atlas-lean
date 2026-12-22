/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.Clock

#print axioms Cslib.Computability.GameOfLife.Signals.clock_periodic
#print axioms Cslib.Computability.GameOfLife.Signals.cellAt_eq_of_notClock
#print axioms Cslib.Computability.GameOfLife.Signals.clock_next_cycle

open Cslib.Computability.GameOfLife.Signals

-- Signed clock phases use Euclidean remainders, including negative time.
example : clock (-586) = true ∧ clock (-565) = true ∧ clock (-564) = false := by decide
example : clock 21 = true ∧ clock 22 = false ∧ clock 585 = false ∧ clock 586 = true := by
  decide

-- Negative cell history is false; the first cycle changes exactly at tick 586.
example (env : ℕ → Bool) : cellAt env (-1) = false := by simp [cellAt]
example (env : ℕ → Bool) : cellAt env 0 = env 0 := by simp [cellAt]
example (env : ℕ → Bool) : cellAt env 585 = env 0 := by simp [cellAt]
example (env : ℕ → Bool) : cellAt env 586 = env 1 := by simp [cellAt]

-- Exercise every exact signal form on both sides of the pulse endpoint.
example : ExactKind.eval (fun _ => true) 21 .clock = true ∧
    ExactKind.eval (fun _ => true) 21 .notClock = false ∧
    ExactKind.eval (fun _ => true) 21 .thisCell = true ∧
    ExactKind.eval (fun _ => true) 21 .thisCellClock = true ∧
    ExactKind.eval (fun _ => true) 21 .thisCellNotClock = false := by decide
example : ExactKind.eval (fun _ => true) 22 .clock = false ∧
    ExactKind.eval (fun _ => true) 22 .notClock = true ∧
    ExactKind.eval (fun _ => true) 22 .thisCell = true ∧
    ExactKind.eval (fun _ => true) 22 .thisCellClock = false ∧
    ExactKind.eval (fun _ => true) 22 .thisCellNotClock = true := by decide

-- The inclusive 22-tick bound reaches the pulse endpoint without changing the cell.
example (env : ℕ → Bool) : cellAt env 0 = cellAt env 22 :=
  cellAt_eq_of_notClock env 22 0 (by decide) (by decide) (by decide)

-- The earliest allowed delay advances one full cycle, even at natural time zero.
example : 0 ≤ 0 % 586 ∧ 0 ≤ (0 : ℤ) - (-586) ∧
    ((0 : ℤ) - (-586)).toNat / 586 = 0 / 586 + 1 :=
  clock_next_cycle 0 0 (-586) (by decide) (by decide) (by decide)
