/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareBranches

/-!
# The first eight positions in the long list

The eighth entry introduces 953. Expand several levels of the
exponent choices there before splitting the two remaining places.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

set_option maxRecDepth 300000 in
set_option maxHeartbeats 64000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the first eight positions of `squareBands`. -/
theorem squareBands_start : Excludes false (squareBands.take 8) := by
  iterate 11 apply Excludes.step
  apply Excludes.split 4
  · exact Excludes.check (by decide +kernel)
  iterate 5 apply Excludes.step
  apply Excludes.split 4
  · iterate 4 apply Excludes.step
    apply Excludes.split 10
    · exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 23
    · apply Excludes.split 9
      · apply Excludes.split 3
        · apply Excludes.split 1
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 3
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 6
      · apply Excludes.split 3
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 4
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 21
    · apply Excludes.split 10
      · apply Excludes.split 4
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 5
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 13
    · apply Excludes.split 6
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 7
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  iterate 4 apply Excludes.step
  apply Excludes.split 2
  · exact Excludes.check (by decide +kernel)
  apply Excludes.step
  apply Excludes.split 23
  · apply Excludes.split 8
    · apply Excludes.split 2
      · apply Excludes.split 1
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 7
    · apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 4
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 21
  · apply Excludes.split 10
    · apply Excludes.split 5
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 5
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 12
  · apply Excludes.split 6
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 6
  · exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
