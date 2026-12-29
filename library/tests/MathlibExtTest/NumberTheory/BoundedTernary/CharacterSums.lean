/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.CharacterSums

open MathlibExt.NumberTheory.BoundedTernary Finset

-- The cyclic primitive recovers a full period starting at any positive integer.
example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hn : χ ≠ 1) (m : ℕ) :
    ∑ a ∈ Ioc m (m + q), χ a = 0 := by
  rw [sum_Ioc_eq_partialSum_sub χ hn (Nat.le_add_right _ _)]
  simp
