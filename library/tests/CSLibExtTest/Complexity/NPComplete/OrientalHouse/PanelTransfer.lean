/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.PanelTransfer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- In a single column the two caps force the literal to match the vertical input.
example (P : Plan) [DecidableEq P.Edge] (one : P.cols = 1) (i : ℕ) (hi : i < P.rows)
    (w a e b : Bool) : P.patches.Allows i 0 w a e b ↔
      w = false ∧ e = true ∧ b = a ∧ Logic.maskAt P.cols P.bits i 0 = some a := by
  rw [PanelTransfer.transfer P i 0 hi P.width, Crossing.stack_run, Logic.run_eq]
  simp only [one, Nat.zero_add, forall_const, Option.some.injEq, List.cons.injEq]
  cases w <;> cases e <;> simp [eq_comm (a := a)]
