/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CubicTile.Fan

open MetaMathlibExt.Complexity.NPComplete.CubicTile.Book

-- The west port and the first interior site each reserve a slot for the upper page.
example : capacity 18 = 2 ∧ capacity 311 = 2 ∧ capacity 294 = 3 := by decide

-- The two alternatives at site 294 do not require a fourth slot.
example (odd neg : Bool) : (fan odd neg 294).card ≤ 3 := fan_card_le odd neg 294

example : fanKey 10 9 < fanKey 10 3 ∧ fanKey 10 3 < fanKey 10 468 ∧
    fanKey 10 468 < fanKey 10 11 := by decide

example {odd neg : Bool} {w : ℕ} (hw : w ∈ fan odd neg 40) : slot odd neg 40 w < 2 :=
  slot_lt hw
