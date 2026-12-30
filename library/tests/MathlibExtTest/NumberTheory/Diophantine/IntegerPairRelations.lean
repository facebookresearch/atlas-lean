/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Diophantine.IntegerPairRelations

/-! # Integer pair relations with different choices of divisibility away from $(n,1)$ -/

namespace MetaMathlibExt.IntegerPairRelations

private def model (elsewhere : Prop) : IntegerPairRelations where
  divides p q := if p.2 = 1 then q.1 = p.1 * q.2 else elsewhere
  zero p := p.2 = 0
  swaps p q := p.swap = q
  divides_iff _ _ _ := by simp
  zero_iff _ _ := Iff.rfl
  swaps_iff _ _ _ _ := by simp [and_comm]

example : (model True).divides (1, 0) (0, 1) ∧ ¬(model False).divides (1, 0) (0, 1) := by
  simp [model]

example : (model False).swaps (-2, 3) (3, -2) := by
  rw [swaps_iff_divides]
  simp [model]

-- The difference test holds but the sum test fails.
example : ¬(model True).swaps (-2, 3) (0, 1) := by
  rw [swaps_iff_divides]
  simp [model]

-- The sum test holds but the difference test fails.
example : ¬(model False).swaps (-2, 3) (4, -1) := by
  rw [swaps_iff_divides]
  simp [model]

example : (model True).swaps (-2, 3) (3, -2) := by
  rw [swaps_iff_exists_add]
  exact ⟨by simp [model], (5, -5), by decide, by simp [model]⟩

example : (model False).zero (-7, 0) := by
  rw [zero_iff_mem_zmultiples]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-7, by decide⟩

example : (model True).divides (-3, 1) (6, -2) := by
  rw [divides_iff_mem_zmultiples]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-2, by decide⟩

end MetaMathlibExt.IntegerPairRelations
