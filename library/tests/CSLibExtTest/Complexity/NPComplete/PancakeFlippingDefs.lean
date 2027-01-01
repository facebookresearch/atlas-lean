/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlippingDefs

/-!
# Encoding permutation instances

The budget distinguishes the two instances with the same transposition.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : WellFormed ([2, 1], 0) := List.Perm.swap _ _ _

example : ¬ PancakeFlippingFeasible ([2, 1], 0) := by
  rintro ⟨rs, h, _, he⟩
  obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
  contradiction

example : pancakeFlippingDec
    (MetaMathlibExt.BitstringEncoding.bitEncode (([2, 1], 1) : PancakeFlippingInstance)) := by
  simp only [pancakeFlippingDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨List.Perm.swap _ _ _, [2], by decide, by simp, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
