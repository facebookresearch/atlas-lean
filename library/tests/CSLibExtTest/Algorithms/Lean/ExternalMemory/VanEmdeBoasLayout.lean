/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.ExternalMemory.VanEmdeBoasLayout
import Batteries.Tactic.Lint

namespace Cslib.Algorithms.Lean.VanEmdeBoasLayout.Tests

private def full : ℕ → BinaryTree Unit
  | 0 => .nil
  | n + 1 => .node () (full n) (full n)

example : (vanEmdeBoasLayout Unit).1 .nil = #[] := by decide +kernel

example {α : Type*} (a : α) : (vanEmdeBoasLayout α).1 (.node a .nil .nil) = #[[]] :=
  (vanEmdeBoasLayout α).2.2.1 a

-- With equal labels the addresses still distinguish all fifteen node occurrences.
-- At height four the top three nodes come first, unlike ordinary preorder.
example : (vanEmdeBoasLayout Unit).1 (full 4) =
    #[[], [false], [true],
      [false, false], [false, false, false], [false, false, true],
      [false, true], [false, true, false], [false, true, true],
      [true, false], [true, false, false], [true, false, true],
      [true, true], [true, true, false], [true, true, true]] := by decide +kernel

-- At odd height five the top has two levels and all four bottom trees have three.
example : ((bottomTrees 2 (full 5)).map fun b => (b.1, b.2.height)) =
    [([false, false], 3), ([false, true], 3), ([true, false], 3), ([true, true], 3)] := by
  decide

end Cslib.Algorithms.Lean.VanEmdeBoasLayout.Tests

#print axioms Cslib.Algorithms.Lean.VanEmdeBoasLayout.vanEmdeBoasLayout
#lint only unusedArguments in CSLibExt.Algorithms.Lean.ExternalMemory.VanEmdeBoasLayout
