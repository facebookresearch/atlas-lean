/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMSortedStages

/-! A read/write alias, two competing writes, and a disabled processor. -/

open Cslib.Parallel.PRAM

private def race : PramProg ℕ 3 where
  readAddr i := if i = 0 then 1 else 0
  compute i v := v + i.val + 7
  writeAddr i := if i = 1 then none else some 1

example : (compileStep race).length = 6 := (compileStep_spec race).1

example (init : ℕ → ℕ) :
    run (compileStep race) init 7 = init 7 + 7 := by
  rw [(compileStep_spec race).2.2 (fun a => init (6 + a)) init (fun _ => rfl) 1]
  rfl

example (init : ℕ → ℕ) : run (compileStep race) init 6 = init 6 := by
  rw [(compileStep_spec race).2.2 (fun a => init (6 + a)) init (fun _ => rfl) 0]
  rfl

example : ¬ SeparateBanks (pointerJumpStep id 2) := fun h => h 0 0 rfl
