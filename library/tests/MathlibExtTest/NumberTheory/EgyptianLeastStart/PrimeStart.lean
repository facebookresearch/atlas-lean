/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.PrimeStart

/-!
# A forbidden prime exists already at height two
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example : ∃ p : ℕ, p.Prime ∧ ∀ s : Finset ℕ, p ∈ s → (∀ n ∈ s, p ≤ n ∧ n ≤ 2) →
    ∑ n ∈ s, (1 : ℚ) / n ≠ 1 := by
  obtain ⟨p, hp, _, h⟩ := forbidden_prime (show 1 < 2 by decide)
  exact ⟨p, hp, h⟩
