/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMBroadcast

/-! Checks on a short run, a long run, and the boundary between them. -/

open Cslib.Parallel.PRAM Routing

private def requests (i : Fin 5) : ℕ := if i < 2 then 1 else 3

example : accepts requests 2 1 = false := by decide
example : accepts requests 2 2 = false := by decide
example : accepts requests 2 4 = true := by decide
example : (broadcast (α := ℕ) requests 3).length = 7 := by decide

example (m : ℕ → ℕ) :
    run (broadcast requests (Nat.clog 2 5)) m (bank (side (Nat.clog 2 5)) (4 : Fin 5)) =
      m 13 := by
  have hm : Monotone requests := by
    intro i j hij
    unfold requests
    split <;> split <;> omega
  exact (broadcast_correct hm m).1 4
