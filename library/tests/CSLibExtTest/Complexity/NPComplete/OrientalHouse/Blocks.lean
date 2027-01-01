/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Blocks

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Block

-- The west-facing seed has north and south encoded by the two horizontal arrows.
example : (frame 3).n = 3 ∧ (frame 3).s = 4 ∧ (frame 3).w = 2 := by decide

-- The last slot lies below the first, with sender and receiver reversed.
example : corner (Core.column (w := 6) 11, 0) (face (w := 6) 11) = (1, 1) ∧
    corner (Core.column (w := 6) 11, 0) (face (w := 6) 11 + 1) = (0, 1) := by decide
