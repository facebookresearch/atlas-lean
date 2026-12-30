/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Programs

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

example : (program none).length = 24 ∧ (program (some false)).length = 28 ∧
    (program (some true)).length = 30 := by decide

example : Op.check 5 [.dup 4] = false ∧ Op.check 2 [.nand 1] = false := by decide

example (a x : Bool) : Op.run (program none) [a, x] = [x, a] := by
  simpa [update] using (program_spec none).2 a x

example : Op.run (program (some false)) [false, false] = [false, true] := by
  exact (program_spec (some false)).2 _ _

example : Op.run (program (some true)) [false, false] = [false, false] := by
  exact (program_spec (some true)).2 _ _
