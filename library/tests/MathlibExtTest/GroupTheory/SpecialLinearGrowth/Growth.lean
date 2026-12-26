/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Growth

/-!
# The common degree and length cover the individual tests
-/

open MetaMathlibExt.SpecialLinearGrowth

example (n : ℕ) : n * (2 * n) ≤ degree n ∧ (n * n) * 2 ≤ degree n ∧
    torusDegree n ≤ degree n := by
  unfold degree
  omega

example (n : ℕ) : (n + 2) * (connectorBound n + 2) ≤ powerLength n :=
  Nat.le_add_left _ _
