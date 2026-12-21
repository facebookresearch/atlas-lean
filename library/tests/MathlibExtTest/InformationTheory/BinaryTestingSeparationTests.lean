/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTestingSeparation

public section

open MathlibExt.InformationTheory

-- The first experiment never errs and the second always errs on this event.
-- The comparison remains valid at the support mismatch (the right hand side is infinite).
example : binaryRelativeEntropy ⟨1/4, by constructor <;> norm_num⟩
    (unitInterval.symm ⟨1/4, by constructor <;> norm_num⟩) ≤ binaryRelativeEntropy 0 1 := by
  apply binaryRelativeEntropy_le_of_separated
  · norm_num
  · norm_num
  · exact bot_le
  · exact le_top

-- Both alternatives lie strictly inside the probability interval and the right side is finite.
example :
    let δ : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
    let p : unitInterval := ⟨1 / 8, by constructor <;> norm_num⟩
    let q : unitInterval := ⟨7 / 8, by constructor <;> norm_num⟩
    binaryRelativeEntropy δ (unitInterval.symm δ) ≤ binaryRelativeEntropy p q ∧
      binaryRelativeEntropy p q < ⊤ := by
  intro δ p q
  constructor
  · apply binaryRelativeEntropy_le_of_separated
    · norm_num [δ]
    · norm_num [δ]
    · change (1 / 8 : ℝ) ≤ 1 / 4; norm_num
    · change 1 - (1 / 4 : ℝ) ≤ 7 / 8; norm_num
  · apply lt_top_iff_ne_top.mpr
    intro htop
    rcases (binaryRelativeEntropy_eq_top_iff p q).mp htop with h | h <;>
      have he := congrArg Subtype.val h.1 <;> norm_num [q] at he
