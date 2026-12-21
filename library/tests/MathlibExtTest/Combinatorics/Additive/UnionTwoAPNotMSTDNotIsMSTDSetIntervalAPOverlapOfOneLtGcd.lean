/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapOfOneLtGcd
import Mathlib.Tactic.NormNum

/-! # Tests for the overlapping progression whose denominators share a factor -/

namespace MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapOfOneLtGcd

open MetaMathlibExt

-- Equal denominators 2 and 2 with a genuinely fractional start and step.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 / 2) 2 (5 / 2)) := by
  apply not_isMSTDSet_intervalAP_overlap_of_one_lt_gcd 3 2 _ _ 0 2 1 1 2 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Zero denominator for the start: an integral start with a fractional step.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet 1 2 (7 / 3)) := by
  apply not_isMSTDSet_intervalAP_overlap_of_one_lt_gcd 3 2 _ _ 1 2 1 1 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp) (by norm_num) (by norm_num) (by norm_num)

-- Zero start with a longer interval and progression.
example : ¬ IsMSTDSet (realIntervalSet 4 ∪ realAPSet 0 3 (7 / 2)) := by
  apply not_isMSTDSet_intervalAP_overlap_of_one_lt_gcd 4 3 _ _ 0 3 1 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp) (by norm_num) (by norm_num) (by norm_num)

-- Unequal denominators 6 and 4 sharing the factor 2.
example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 / 6) 2 (9 / 4)) := by
  apply not_isMSTDSet_intervalAP_overlap_of_one_lt_gcd 3 2 _ _ 0 2 1 1 6 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTDNotIsMSTDSetIntervalAPOverlapOfOneLtGcd
