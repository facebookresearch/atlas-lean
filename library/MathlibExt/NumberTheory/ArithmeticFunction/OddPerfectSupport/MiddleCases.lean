/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-!
# Separate trees for seven exponents of five

Each computation starts with a known exponent of five and an open term
at seven. We expand only the larger subtrees and split their children
into consecutive batches for separate kernel checks.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

-- The separate reductions share a memory budget.
set_option Elab.async false

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `6` of five. -/
theorem case6 : Excludes false (startAt 6) := by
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
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `10` of five. -/
theorem case10 : Excludes false (startAt 10) := by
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
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `12` of five. -/
theorem case12 : Excludes false (startAt 12) := by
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
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `22` of five. -/
theorem case22 : Excludes false (startAt 22) := by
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
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `30` of five. -/
theorem case30 : Excludes false (startAt 30) := by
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
        apply Excludes.split 5
        · exact Excludes.check (by decide +kernel)
        exact Excludes.check (by decide +kernel)
      apply Excludes.split 1
      · exact Excludes.check (by decide +kernel)
      exact Excludes.check (by decide +kernel)
    apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `32` of five. -/
theorem case32 : Excludes false (startAt 32) := by
  iterate 5 apply Excludes.step
  apply Excludes.split 1
  · exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 16000000 in
-- Allow the kernel to reduce a whole batch of finite search trees.
/-- Exclude the initial state with exponent `38` of five. -/
theorem case38 : Excludes false (startAt 38) := by
  iterate 4 apply Excludes.step
  apply Excludes.split 1
  · apply Excludes.step
    apply Excludes.split 1
    · exact Excludes.check (by decide +kernel)
    exact Excludes.check (by decide +kernel)
  exact Excludes.check (by decide +kernel)

end MetaMathlibExt.OddPerfectSupport
