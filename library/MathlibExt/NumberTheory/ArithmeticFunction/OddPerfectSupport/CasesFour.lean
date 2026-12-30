/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-!
# The fourth power of five

Start from the exact exponent four. Splitting at successive choices
of the least unlisted prime keeps the individual checks small.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

-- The separate reductions share a memory budget.
set_option Elab.async false

set_option maxRecDepth 300000 in
set_option maxHeartbeats 32000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `4` of five. -/
theorem case4 : Excludes false (startAt 4) := by
  iterate 3 apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · apply Excludes.step
          apply Excludes.split 8
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 8
        · apply Excludes.split 7
          · apply Excludes.split 5
            · exact Excludes.check (by decide +kernel)
            exact Excludes.check (by decide +kernel)
          apply Excludes.step
          apply Excludes.split 1
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 6
        · apply Excludes.split 3
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 3
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 7
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 2
        · apply Excludes.step
          apply Excludes.split 1
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 4
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
