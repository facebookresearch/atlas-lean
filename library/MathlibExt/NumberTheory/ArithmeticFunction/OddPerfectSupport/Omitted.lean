/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-!
# Omitting a large Euler prime

Here the exponent of five is at least forty. The capacity for visible
primes falls to nine, and the upper estimate includes a factor allowing
for the missing prime.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

-- The separate reductions share a memory budget.
set_option Elab.async false

set_option maxRecDepth 300000 in
set_option maxHeartbeats 32000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with the Euler prime omitted and five
raised to an exponent of at least forty. -/
theorem case0 : Excludes true (startAt 0) := by
  iterate 2 apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · apply Excludes.step
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 4
        · apply Excludes.split 2
          · exact Excludes.check (by decide +kernel)
          apply Excludes.split 1
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        apply Excludes.split 3
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 1
      · apply Excludes.step
        apply Excludes.split 1
        · iterate 13 apply Excludes.step
          apply Excludes.split 16
          · exact Excludes.check (by decide +kernel)
          exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
