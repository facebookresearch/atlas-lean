/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorWeights

open MetaMathlibExt MetaMathlibExt.Somer Real

-- With both pairs equal to the Fibonacci parameters and g = 1, the discriminant is five.
example : ∃ (F : ℕ → ℝ) (C : ℝ), ∀ n : ℕ, 0 < n →
    |log (5 * (Nat.fib n : ℝ) ^ 2) - ∑ d ∈ n.divisors, F d| ≤ C + 2 * log n := by
  let L := fibonacciLucasParams
  let W (n : ℕ) := (L.p ^ 2 - 4 * L.q) * lucasU L n ^ 2
  have hd : L.p ^ 2 - 4 * L.q ≠ 0 := by decide
  have hu (n : ℕ) (hn : 0 < n) : lucasU L n ≠ 0 := by
    rw [show L = fibonacciLucasParams from rfl, lucasU_fibonacciLucasParams]
    exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  obtain ⟨F, C, _, h⟩ := first_appearance_sum (L := L) (T := L) (W := W) (g := 1)
    one_pos (by simp) (by decide) hd hd (fun n hn ↦
      ⟨hu n hn, hu n hn, mul_ne_zero hd (pow_ne_zero 2 (hu n hn)), by simp [W], dvd_rfl⟩)
  refine ⟨F, C, fun n hn ↦ ?_⟩
  have hw : W n = 5 * (Nat.fib n : ℤ) ^ 2 := by
    unfold W L
    rw [lucasU_fibonacciLucasParams]
    rfl
  simpa [hw, Int.natAbs_mul, Int.natAbs_pow] using h n hn
