/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.FiniteBase

/-!
# The last positive input and the first input at eleven
-/

open MathlibExt.PartitionCongruences UpperHalfPlane PowerSeries

attribute [local instance] Packed.primeEleven

example : ∃ (F : ℕ → ℍ → ℂ) (A : ℕ → ℂ⟦X⟧),
    Family (integral 11) 11 F A ∧ Good 11 F 0 56 ∧ Good 11 F 1 0 := by
  obtain ⟨F, A, h, hb⟩ := base_eleven
  exact ⟨F, A, h, hb 0 56 (by decide) (.inr (by decide)) (by decide),
    hb 1 0 le_rfl (.inl ⟨rfl, rfl⟩) (by decide)⟩
