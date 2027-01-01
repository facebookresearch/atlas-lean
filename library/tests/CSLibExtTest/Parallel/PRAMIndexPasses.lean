/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Parallel.PRAMIndexPasses

/-! Check that scatter and shifted reads use the sorted positions. -/

open Cslib.Parallel.PRAM Routing Routing.Index

private def key (i : Fin 3) : ℕ ×ₗ Fin 3 := toLex (if i = 0 then 4 else 1, i)

private def order : Equiv.Perm (Fin 3) := Equiv.addRight 1

example : indexRecord key order 0 = some (toLex (toLex (1, 2), 0)) := by decide
example : indexRecord key order 2 = some (toLex (toLex (0, 1), 2)) := by decide
example : (localState key order (accepts (tags key order) 1) 1).count = 1 := by decide
example : (localState key order (accepts (tags key order) 2) 2).count = 0 := by decide
