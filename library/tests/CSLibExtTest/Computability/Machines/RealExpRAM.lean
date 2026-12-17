/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RealExpRAM

/-! # Fuel and addressing checks for the real RAM with exponentiation -/

@[expose] public section

namespace CSLibExtTest.Computability.RealExpRAM

open Cslib.Computability.RealExpRAM

/-- One arithmetic step is not a complete run: the halt also costs a step. Exponentiating
an input word produces its actual exponential, not a preloaded value. -/
theorem exp_then_halt (x : ℝ) :
    run [.exp 0 1, .halt] 1 0 (fun _ => x) = none ∧
    (run [.exp 0 1, .halt] 2 0 (fun _ => x)).map (fun mem => mem 0) = some (Real.exp x) := by
  simp [run]

/-- Read through the address in register 0, increment the value, and write it back through
that same address. The pointer remains an address; it is not the destination value. -/
example :
    (run [.literal 0 5, .literal 5 7, .read 1 0, .literal 2 1, .add 1 1 2,
        .write 0 1, .halt] 7 0 (fun _ => 0)).map (fun mem => (mem 0, mem 5)) = some (5, 8) := by
  norm_num [run, Function.update_apply]

/-- A fractional address is rejected rather than rounded to the nearest register. -/
example : run [.read 1 0, .halt] 2 0 (fun _ => 1 / 2) = none := by
  have h : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  norm_num [run, h]

end CSLibExtTest.Computability.RealExpRAM
