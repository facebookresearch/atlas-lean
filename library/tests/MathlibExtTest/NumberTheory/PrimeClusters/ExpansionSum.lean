/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClusters.ExpansionSum

open MathlibExt.NumberTheory.PrimeClusters Finset

-- The squared cutoff allows the product of the two distinct primes, but not all three.
example : 24 ∈ sieveModuli {2, 3, 5} 4 3 ∧ 120 ∉ sieveModuli {2, 3, 5} 4 3 := by
  decide

-- With no primes, the exponential factor and divisor weight at modulus one are both one.
example (δ : ℕ → ℝ) (h : 0 ≤ δ 1) :
    (∑ s ∈ shortSubsets ∅ 1, ∑ t ∈ shortSubsets ∅ 1,
      expansionBound (s ∪ t) 1 2 δ) ≤ δ 1 := by
  have hm : sieveModuli ∅ 1 1 = {1} := by decide
  simpa [hm] using expansion_sum (P := ∅) (R := 1) (δ := δ) 2 one_pos
    (by simp) (by simp [hm,h])
