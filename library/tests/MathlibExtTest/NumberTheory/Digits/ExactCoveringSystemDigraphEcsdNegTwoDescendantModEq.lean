/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoDescendantModEq
import Mathlib.Tactic.NormNum

/-!
# Tests for descendants of `G(-2n + a₁, -2n + a₂)` modulo `|a₁ - a₂|`

In `G(-2n + 1, -2n + 4)`, `2` is a `2`-descendant of `0`, and the congruence for it holds modulo
`3`. The integer `3` is not a `1`-descendant of `0`.
-/

namespace MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoDescendantModEq

open MetaMathlibExt

/-- In `G(-2n + 1, -2n + 4)`, `2` is a `2`-descendant of `0`. -/
private theorem two_descendant : IsKDescendant (ecsdAdj ![-2, -2] ![1, 4]) 2 0 2 :=
  -- the walk `0 → 1 → 2`
  ⟨1, ⟨0, rfl, (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))⟩,
    (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inr (by norm_num))⟩

/-- The congruence for this `2`-descendant: `2 ≡ -1` modulo `3`. -/
example : (2 : ℤ) ≡ (-2) ^ 2 * 0 + 1 * ((1 - (-2) ^ 2) / 3) [ZMOD |1 - 4|] :=
  ecsd_neg_two_descendant_modEq 1 4 0 2 2 two_descendant

/-- In `G(-2n + 1, -2n + 4)`, `3` is not a `1`-descendant of `0`. -/
example : ¬ IsKDescendant (ecsdAdj ![-2, -2] ![1, 4]) 1 0 3 := by
  intro h
  -- every `1`-descendant of `0` is `1` modulo `3`
  have h' := ecsd_neg_two_descendant_modEq 1 4 0 3 1 h
  revert h'
  decide

end MathlibExtTest.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoDescendantModEq
