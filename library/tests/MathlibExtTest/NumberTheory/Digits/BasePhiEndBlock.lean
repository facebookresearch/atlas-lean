/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiRepresentations

/-! # Checks for end blocks of consecutive base phi expansions -/

namespace MetaMathlibExt

-- The expansion of 1 has only position 0 occupied, so its central digits are 01 · 0.
example : IsBasePhiExpansion 1 {0} ∧ HasDigitBlock {0} 1 [0, 1, 0] := by
  refine ⟨isBasePhiExpansion_one, ?_⟩
  norm_num [hasDigitBlock_cons, hasDigitBlock_nil]

-- The empty expansion of its predecessor has no occupied digits, so it has 00 · 0.
example : IsBasePhiExpansion 0 ∅ ∧ HasDigitBlock ∅ 1 [0, 0, 0] := by
  refine ⟨isBasePhiExpansion_zero, ?_⟩
  norm_num [hasDigitBlock_cons, hasDigitBlock_nil]

example : 1 ∈ basePhiOccurrences 1 [0, 1, 0] ↔ 0 ∈ basePhiOccurrences 1 [0, 0, 0] :=
  basePhi_end_block_one_iff_pred [0] (by simp) (by decide) 1 le_rfl

end MetaMathlibExt
