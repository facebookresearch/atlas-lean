/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareStart
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareMiddle
public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareEnd

/-!
# Combining the branches through seventeen

Assemble the three portions of the long list and check the
alternatives to each choice that led to it.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Exclude the entire list by combining the two prefixes with the final suffix. -/
theorem squareBands_excluded : Excludes false squareBands :=
  Excludes.split 8 squareBands_start (Excludes.split 64 squareBands_middle squareBands_end)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 64000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the branch named `squareSeventeen` for the square of five. -/
theorem squareSeventeen_excluded : Excludes false squareSeventeen := by
  apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 18
        · apply Excludes.split 3
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.step
      apply Excludes.split 22
      · apply Excludes.split 17
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 5
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 7
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      apply Excludes.step
      apply Excludes.split 24
      · apply Excludes.split 7
        · apply Excludes.split 6
          · exact Excludes.check (by decide +kernel)
          iterate 2 apply Excludes.step
          apply Excludes.split 2
          · iterate 9 apply Excludes.step
            apply Excludes.split 5
            · exact Excludes.check (by decide +kernel)
            apply Excludes.step
            exact Excludes.check (by decide +kernel)
          iterate 9 apply Excludes.step
          apply Excludes.split 5
          · exact Excludes.check (by decide +kernel)
          apply Excludes.step
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 11
        · apply Excludes.split 5
          · exact Excludes.check (by decide +kernel)
          iterate 4 apply Excludes.step
          apply Excludes.split 4
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        iterate 4 apply Excludes.step
        apply Excludes.split 4
        · iterate 3 apply Excludes.step
          apply Excludes.split 2
          · exact Excludes.check (by decide +kernel)
          apply Excludes.step
          exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 48
      · apply Excludes.split 29
        · apply Excludes.split 12
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 7
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 33
      · apply Excludes.split 10
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 22
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.step squareBands_excluded
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 10
    · apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      apply Excludes.split 3
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 8
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 2
  · apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 7
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  apply Excludes.split 2
  · apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
