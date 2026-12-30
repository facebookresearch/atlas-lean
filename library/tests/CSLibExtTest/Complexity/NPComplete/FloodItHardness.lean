/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FloodItHardness

/-! Two neighboring strips demand the same two colors in opposite orders. -/

namespace MetaMathlibExt.Complexity.NPComplete.FloodIt

private def words : List (List ℕ) := [[0, 1], [1, 0]]

private theorem valid : ∀ w ∈ words, Valid 2 w := by
  simp [words, Valid]

-- The center is the final color, and the strip boundaries stay in the background.
example : (square words 2 3).2.1.take 10 = [2, 0, 1, 0, 2, 2, 1, 0, 1, 2] := by decide

example : FloodItFeasible 3 (square words 2 3) := by
  refine ((square_correct (k := 3) le_rfl (by decide) valid).mpr ?_).2
  exact ⟨[0, 1, 0], by decide, by decide, by simp [words]⟩

-- Even with a fourth color, two moves cannot realize both orders.
example : ¬ (WellFormed 4 (square words 2 2) ∧ FloodItFeasible 4 (square words 2 2)) := by
  rw [square_correct (by decide) (by decide) valid]
  rintro ⟨m, hm, -, h⟩
  have a := h [0, 1] (by decide)
  have b := h [1, 0] (by decide)
  have hl : m.length = 2 := le_antisymm hm a.length_le
  have he := (a.eq_of_length hl.symm).trans (b.eq_of_length hl.symm).symm
  contradiction

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (floodItDec 3) :=
  satDec_polyManyOneRed_floodIt 3 le_rfl

end MetaMathlibExt.Complexity.NPComplete.FloodIt
