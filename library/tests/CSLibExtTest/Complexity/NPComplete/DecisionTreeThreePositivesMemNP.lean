/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesMemNP

/-! # Decision table verifier tests -/

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

open DecisionTree (DecisionTreeInstance)

example : decisionTreeThreePositivesDec ∈ Cslib.Complexity.NP :=
  decisionTreeThreePositives_mem_NP

-- A single object needs no test, even though its count is encoded in binary.
example : check ((1, [], 1), [([0], [])]) := by decide

private def split : DecisionTreeInstance := (2, [[false, true]], 2)

-- Exact budget, with the root between its children in table order.
example : check (split, [([0], []), ([0, 1], [0, 0]), ([1], [])]) := by decide

-- The two leaves cannot justify a parent that pays only one unit.
example : ¬check (split, [([0, 1], [0]), ([0], []), ([1], [])]) := by decide

-- Covering the objects in reverse order is not a valid root row.
example : ¬check (split, [([0], []), ([1, 0], [0, 0]), ([1], [])]) := by decide

-- The split and its budget are consistent, but the root repeats 0 instead of covering 2.
example : ¬check ((3, [[false, true, false]], 3),
    [([0, 0, 1], [0, 0, 0]), ([0], []), ([1], [])]) := by decide

-- Even an unused test with four positives invalidates every table.
example (w : List Row) : ¬check ((4, [[true, true, true, true]], 8), w) := by
  intro h
  have hw := (of_decide_eq_true h).1
  exact absurd (hw.2 [true, true, true, true] (by simp)) (by decide)

-- A trailing continuation bit cannot decode as a table.
example : MetaMathlibExt.BitstringEncoding.bitDecode (α := List Row) [true] = none := rfl

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
