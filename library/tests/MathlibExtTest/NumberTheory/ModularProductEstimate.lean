/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularProductEstimate

/-!
# Tests for the explicit modular product sum estimate

At the minimum tuple length, check the sum for modulus `2` and for the unit `3` modulo `4`.
In the latter case the sum is `36` and the main term is `32`, so the estimate bounds `4`.
-/

open MetaMathlibExt

example : modularProductSum 3 2 1 = 1 := by decide

example : (4 : ℝ) ≤ (2 * Real.sqrt 3) ^ 3 * (4 : ℝ) ^ ((9 : ℝ) / 2) * Real.log 4 ^ 3 := by
  have hs : modularProductSum 3 4 3 = 36 := by decide
  have ht : Nat.totient 4 = 2 := by decide
  have h := modularProductSum_explicit_estimate (k := 3) (n := 4) (m := 3)
    le_rfl (by decide) (by decide)
  rw [hs, ht] at h
  norm_num at h ⊢
  exact h
