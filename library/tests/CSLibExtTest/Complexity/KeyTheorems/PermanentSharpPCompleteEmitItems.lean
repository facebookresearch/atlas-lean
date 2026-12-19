/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Emit.ItemsMachine

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid

open Cslib.Complexity.DenseSAT

/-- A grid rule with one fixed vertex and one ladder per cell. -/
def testRule : GridRule := ⟨1, 1, fun _ _ _ _ _ _ _ => false⟩

/-! ### The items map on small inputs -/

/-- Reading the pairs of `10 00` (the formula `x₀`): one clause, one slot, one literal. -/
example : pstats true (pairsOf (encodeCNF [[some true]])) = (1, 1, 1) := by decide

/-- A dangling bit is paired with `false`. -/
example : pairsOf [true] = [(true, false)] := rfl

/-- The total map agrees with the grid items on the formula `x₀`: `2 · 2` cells of
`1 + 1 · 4` vertices. -/
example : itemsMap testRule (encodeCNF [[some true]]) =
    itemsBits (testRule.items [[some true]] 1 1 4) := by decide +kernel

example : (testRule.items [[some true]] 1 1 4).length = 20 := by decide

/-- The specification theorem on the formula `x₀ ∧ ¬x₀`. -/
example : itemsMap testRule (encodeCNF [[some true], [some false]]) =
    itemsBits (testRule.items [[some true], [some false]] 2 1
      (GridRule.ladderLen [[some true], [some false]] 1)) :=
  itemsMap_encodeCNF testRule _ 1 (by simp) (by simp)

/-- Different slots give different items. -/
example : itemsMap testRule (encodeCNF [[some true]]) ≠
    itemsMap testRule (encodeCNF [[some false]]) := by decide +kernel

example : ComplexityTheory.IsPolyTime (itemsMap testRule) := isPolyTime_itemsMap testRule

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid
