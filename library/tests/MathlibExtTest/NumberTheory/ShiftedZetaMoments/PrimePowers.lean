/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.PrimePowers

/-! # The prime cube eight and unit envelope -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments Finset

example :
    (∑ p ∈ Nat.primesLE 8, ((if p = 8 then 1 else 0 : ℕ) +
      (if p ^ 2 = 8 then 1 else 0) + ∑ k ∈ range 8, if p ^ (3 + k) = 8 then 1 else 0)) = 1 := by
  rw [← sum_prime_powers 8 (fun n => if n = 8 then 1 else 0 : ℕ → ℕ)]
  · simp
  · intro n hn
    simp at hn
    subst n
    exact ⟨by decide, (isPrimePow_nat_iff _).mpr ⟨2, 3, Nat.prime_two, by decide, rfl⟩⟩

example (N : ℕ) (f : ℕ → ℝ) (h : ∀ n, 0 < n → ‖f n‖ ≤ 1 / Real.sqrt n) :
    ‖∑ p ∈ N.primesLE, ∑ k ∈ range N, f (p ^ (3 + k))‖ ≤
      4 * ∑' n : ℕ, 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  simpa using prime_tail_le N f zero_le_one h

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
