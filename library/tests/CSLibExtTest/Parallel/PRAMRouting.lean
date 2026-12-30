/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMRouting

/-! Tests for cyclic predecessors and ties among enabled or disabled processors. -/

open Cslib.Parallel.PRAM Routing

example : back 5 2 0 = 3 := by decide
example : first (fun _ : Fin 3 => 7) 2 = false := by decide
example : first (fun _ : Fin 3 => 7) 0 = true := by decide

private def sample : PramProg Bool 3 where
  readAddr i := i
  compute _ := id
  writeAddr i := if i = 1 then none else some 0

example : writeKey sample 1 < writeKey sample 0 ∧ writeKey sample 0 < writeKey sample 2 := by
  decide
