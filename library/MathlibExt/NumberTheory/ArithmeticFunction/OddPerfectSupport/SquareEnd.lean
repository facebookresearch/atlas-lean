/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareBranches

/-!
# The end of the long list

Check the entire suffix with no cutoff on the number of entries
after the first seventy-two positions.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

set_option maxRecDepth 300000 in
set_option maxHeartbeats 64000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude every position after the first seventy-two of `squareBands`. -/
theorem squareBands_end : Excludes false ((squareBands.drop 8).drop 64) := by
  apply Excludes.split 60
  · apply Excludes.split 30
    · apply Excludes.split 17
      · apply Excludes.split 10
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 6
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 14
    · apply Excludes.split 8
      · apply Excludes.split 5
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 9
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 52
  · apply Excludes.split 25
    · apply Excludes.split 12
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 13
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 30
  · apply Excludes.split 14
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 15
  · exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
