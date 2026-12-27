/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Signals

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Crossing

private def unit (x : ℤ) : Cable := ⟨⟨(x, 0), (x + 1, 0)⟩, (0, false), (0, false)⟩

-- A repeated name alone does not identify disconnected segments. A ternary
-- constraint is not a pass-through vertex either.
example : span [] [] [unit 0, unit 1] ∧ ¬ span [] [] [unit 0, unit 2] ∧
    ¬ span [(1, 0)] [] [unit 0, unit 1] := by decide
