/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SquareBands

/-!
# The square of five

Apply the check through seventeen at the first choice after thirteen.
Take the remaining siblings at each stage in consecutive groups.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

set_option maxRecDepth 300000 in
set_option maxHeartbeats 64000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent two of five. -/
theorem case2 : Excludes false (startAt 2) := by
  apply Excludes.step
  apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · exact squareSeventeen_excluded
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · apply Excludes.step
          apply Excludes.split 1
          · apply Excludes.step
            apply Excludes.split 3
            · exact Excludes.check (by decide +kernel)
            exact Excludes.check (by decide +kernel)
          apply Excludes.step
          apply Excludes.split 2
          · apply Excludes.split 1
            · iterate 8 apply Excludes.step
              apply Excludes.split 6
              · exact Excludes.check (by decide +kernel)
              iterate 4 apply Excludes.step
              apply Excludes.split 2
              · exact Excludes.check (by decide +kernel)
              apply Excludes.step
              apply Excludes.split 19
              · exact Excludes.check (by decide +kernel)
              exact Excludes.check (by decide +kernel)
            exact Excludes.check (by decide +kernel)
          apply Excludes.split 6
          · apply Excludes.split 3
            · exact Excludes.check (by decide +kernel)
            exact Excludes.check (by decide +kernel)
          apply Excludes.split 4
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 1
        · apply Excludes.step
          apply Excludes.split 1
          · exact Excludes.check (by decide +kernel)
          apply Excludes.step
          apply Excludes.split 5
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 1
        · iterate 2 apply Excludes.step
          apply Excludes.split 11
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.step
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    iterate 2 apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
