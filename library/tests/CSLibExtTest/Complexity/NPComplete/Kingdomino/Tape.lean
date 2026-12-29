/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Tape

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- The inventory of `core 0` contains exactly twenty cells with one crown. -/
example : ((stock (core 0)).filter (fun c => c.2 == 1)).length = 20 := by decide

/-- The checks for edge `(0, 1)` at index zero have 18 tiles and three one-crown cells. -/
example : (checks ((0, 1), 0)).length = 18 ∧
    ((stock (checks ((0, 1), 0))).filter (fun c => c.2 == 1)).length = 3 := by decide

/-- The ceiling score of the inventory of `core 0` is 100. -/
example : ceilingScore (stock (core 0)) = 100 := by decide +kernel
