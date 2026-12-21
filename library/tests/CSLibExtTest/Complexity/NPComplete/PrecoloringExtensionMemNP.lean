/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecoloringExtensionMemNP

/-!
# Tests for PRECOLORING EXTENSION

The zero entry leaves a vertex free; positive entries prescribe one less than their value.
The empty graph needs no colors, but an isolated vertex still needs a legal color.
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecoloringExtensionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecoloringExtension

example : precoloringExtensionDec ∈ Cslib.Complexity.NP := precoloringExtension_mem_NP

example : precoloringExtensionDec (bitEncode ((2, [(0, 1)], [2, 0], 2) :
    PrecoloringExtensionInstance)) = true := by
  simp only [precoloringExtensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [1, 0], by decide⟩

example : precoloringExtensionDec (bitEncode ((0, [], [], 0) :
    PrecoloringExtensionInstance)) = true := by
  simp only [precoloringExtensionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [], by decide⟩

example : precoloringExtensionDec (bitEncode ((1, [], [3], 2) :
    PrecoloringExtensionInstance)) = false := by
  simp only [precoloringExtensionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, colors, -, hb, hp, -⟩
  have h : colors.getD 0 0 = 2 := hp 0 (by decide) (by decide)
  exact (Nat.ne_of_lt (hb 0 (by decide))) h

example : precoloringExtensionDec (bitEncode ((2, [(0, 1)], [1, 1], 2) :
    PrecoloringExtensionInstance)) = false := by
  simp only [precoloringExtensionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, colors, -, -, hp, he⟩
  exact he (0, 1) (by decide) ((hp 0 (by decide) (by decide)).trans
    (hp 1 (by decide) (by decide)).symm)

example : precoloringExtensionDec (bitEncode ((1, [], [], 1) :
    PrecoloringExtensionInstance)) = false := by
  simp [precoloringExtensionDec, WellFormed]

example : precoloringExtensionDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.PrecoloringExtensionMemNP
