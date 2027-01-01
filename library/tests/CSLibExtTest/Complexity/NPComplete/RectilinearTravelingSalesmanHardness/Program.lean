/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Program

/-! # Checking a sequence of geometric and logical operations -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Program

private def exampleRows : List (List Chip) := [[.right], [.left], [.fork]]

example : check [.nand] exampleRows := by decide +kernel

example : ¬ check [.nand] [[.right], [.wire, .blank]] := by decide +kernel

example : ¬ check [.fork] [[.wire]] := by decide +kernel

example : ¬ check [.reset] [] := by decide +kernel

example : (grid [.nand] exampleRows).Rel .logic [false] [true] :=
  (run_iff (by decide +kernel)).mpr (by decide +kernel)

example : (grid [.nand] exampleRows).Rel .link [false] [false] :=
  (run_iff (by decide +kernel)).mpr (by decide +kernel)

example : ¬ (grid [.nand] exampleRows).Rel .logic [false, true] [true] := by
  rw [run_iff (by decide +kernel)]
  decide +kernel
