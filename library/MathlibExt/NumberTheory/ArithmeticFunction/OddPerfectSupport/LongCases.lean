/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-!
# An exact exponent of thirty-six

Expand the larger branches rooted at the exact power of five and
check consecutive batches of children separately.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

-- The separate reductions share a memory budget.
set_option Elab.async false

set_option maxRecDepth 300000 in
set_option maxHeartbeats 32000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `36` of five. -/
theorem case36 : Excludes false (startAt 36) := by
  iterate 3 apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        apply Excludes.split 6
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
    apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      apply Excludes.step
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · exact Excludes.check (by decide +kernel)
        iterate 8 apply Excludes.step
        apply Excludes.split 5
        · exact Excludes.check (by decide +kernel)
        iterate 4 apply Excludes.step
        apply Excludes.split 2
        · exact Excludes.check (by decide +kernel)
        apply Excludes.step
        exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
