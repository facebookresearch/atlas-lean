/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareBranches

/-!
# The next sixty-four positions in the long list

These subtrees start after the entry introducing 953. We subdivide
the list again wherever a single choice needs several checks.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

set_option maxRecDepth 300000 in
set_option maxHeartbeats 64000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the next sixty-four positions after the first eight of `squareBands`. -/
theorem squareBands_middle : Excludes false ((squareBands.drop 8).take 64) := by
  apply Excludes.split 25
  · apply Excludes.split 9
    · apply Excludes.split 8
      · apply Excludes.split 3
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      iterate 12 apply Excludes.step
      apply Excludes.split 4
      · apply Excludes.step
        apply Excludes.split 3
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 22
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.step
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      apply Excludes.step
      apply Excludes.split 22
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 2
    · iterate 13 apply Excludes.step
      apply Excludes.split 5
      · apply Excludes.split 4
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 21
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 7
    · exact Excludes.check (by decide +kernel)
    apply Excludes.split 1
    · iterate 10 apply Excludes.step
      apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      apply Excludes.step
      exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 27
  · apply Excludes.split 13
    · apply Excludes.split 1
      · iterate 9 apply Excludes.step
        apply Excludes.split 2
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 12
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 11
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 5
    · apply Excludes.split 4
      · exact Excludes.check (by decide +kernel)
      iterate 9 apply Excludes.step
      apply Excludes.split 2
      · exact Excludes.check (by decide +kernel)
      apply Excludes.step
      exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 11
  · apply Excludes.split 4
    · apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 5
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  iterate 6 apply Excludes.step
  apply Excludes.split 9
  · iterate 4 apply Excludes.step
    apply Excludes.split 17
    · exact Excludes.check (by decide +kernel)
    apply Excludes.step
    exact Excludes.check (by decide +kernel)
  iterate 4 apply Excludes.step
  apply Excludes.split 2
  · exact Excludes.check (by decide +kernel)
  apply Excludes.step
  apply Excludes.split 40
  · exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
