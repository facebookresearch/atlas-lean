/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.SquarefulTwoPowOmegaAsymptotic

/-! # The squareful `2 ^ ω(n)` asymptotic at integer points -/

namespace MathlibExtTest.NumberTheory.ArithmeticFunction
namespace SquarefulTwoPowOmegaAsymptotic

-- At a natural number `N`, the sum runs over `1 ≤ n ≤ N`.
open Classical in
example : ∃ C₁ C₂ C₃ C₄ c K : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |∑ n ∈ Finset.Icc 1 N, (if Nat.IsKFull 2 n then
          (2 : ℝ) ^ ArithmeticFunction.cardDistinctFactors n else 0) -
        (C₁ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log N + C₂ * (N : ℝ) ^ ((1 : ℝ) / 2) +
          C₃ * (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log N + C₄ * (N : ℝ) ^ ((1 : ℝ) / 3))| ≤
      K * (N : ℝ) ^ ((1 : ℝ) / 4) *
        Real.exp (c * (Real.log N / Real.log (Real.log N)) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C₁, C₂, C₃, C₄, c, K, x₀, hc, h⟩ :=
    MetaMathlibExt.squareful_two_pow_omega_sum_asymptotic
  refine ⟨C₁, C₂, C₃, C₄, c, K, hc, ⌈x₀⌉₊, fun N hN => ?_⟩
  have := h N (Nat.ceil_le.mp hN)
  rwa [Nat.floor_natCast] at this

end SquarefulTwoPowOmegaAsymptotic
end MathlibExtTest.NumberTheory.ArithmeticFunction
