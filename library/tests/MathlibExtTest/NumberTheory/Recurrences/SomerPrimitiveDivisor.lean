/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisor
import MathlibExt.NumberTheory.LucasSequence

open Filter MetaMathlibExt

-- The new divisor avoids the common parameter factors once index two is in the past.
example (L : LucasSequenceParams)
    (ho : ∀ α β : ℂ, α + β = L.p → α * β = L.q → β ≠ 0 → ∀ k : ℕ, 0 < k → (α / β) ^ k ≠ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lucasU L n ∧ ¬ (p : ℤ) ∣ L.p := by
  filter_upwards [somer_eventually_has_primitive_prime_divisor L.p L.q (lucasU L)
    (lucasU_zero L) (lucasU_one L) (lucasU_add_two L) L.q_ne_zero ho,
    eventually_gt_atTop 2] with n hn hn2
  obtain ⟨p, hp, hd, hf⟩ := hn
  refine ⟨p, hp, hd, ?_⟩
  simpa [lucasU] using hf 2 (by decide) hn2
