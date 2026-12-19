/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapCoprimeDen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the three overlap cases of Lemma 19 -/

namespace MetaMathlibExt

private lemma half_not_nat : (1 / 2 : ℝ) ∉ Set.range ((↑) : ℕ → ℝ) := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · norm_num at hk
  · have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast at hk
    linarith

-- Zero is allowed in the irrational-start, rational-step branch.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (Real.sqrt 2) 2 0) := by
  apply not_isMSTDSet_intervalAP_overlap_of_coprime_den 3 2 _ _ (by decide) (by decide)
  · exact Real.sqrt_pos.2 (by norm_num)
  · norm_num
  · refine Or.inl ⟨irrational_sqrt_two, ⟨0, by norm_num⟩, ?_⟩
    exact fun k hk => (Nat.cast_pos.2 hk : (0 : ℝ) < k).ne

-- The rational start may be a half-integer and the irrational step may be negative.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 / 2) 2 (-Real.sqrt 2)) := by
  apply not_isMSTDSet_intervalAP_overlap_of_coprime_den 3 2 _ _ (by decide) (by decide)
  · norm_num
  · norm_num
  · exact Or.inr (Or.inl ⟨⟨1 / 2, by norm_num⟩, half_not_nat, irrational_sqrt_two.neg⟩)

-- Reduced, coprime denominators 3 and 2 give a genuinely rational configuration.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 / 3) 2 (1 / 2)) := by
  apply not_isMSTDSet_intervalAP_overlap_of_coprime_den 3 2 _ _ (by decide) (by decide)
  · norm_num
  · norm_num
  · exact Or.inr (Or.inr ⟨0, 0, 1, 1, 3, 2, by decide, by decide, by decide, by decide,
      by decide, by decide, by norm_num, by norm_num, half_not_nat⟩)

end MetaMathlibExt
