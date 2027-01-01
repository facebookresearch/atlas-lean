/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.SemiprimeExpansion

/-! Tests of the empty and three-term semiprime expansions. -/

open MetaMathlibExt Asymptotics Real Filter

-- The empty truncation gives a bound for the count itself.
example : (fun x : ℝ => (almostPrimeCounting 2 ⌊x⌋₊ : ℝ)) =O[atTop]
    fun x => x * log (log x) / log x := by
  obtain ⟨_, _, _, h⟩ := semiprime_count_asymptotic_expansion
  simpa using h 0

-- At the third order, the constant multiplying the new term can be left unspecified.
example : ∃ b : ℝ, (fun x : ℝ => (almostPrimeCounting 2 ⌊x⌋₊ : ℝ) - x / log x *
    (log (log x) + meisselMertensConstant + (log (log x) +
      (meisselMertensConstant - 1 - eulerMascheroniConstant -
        ∑' p : Nat.Primes, log (p : ℕ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)))) / log x +
      2 * (log (log x) + b) / log x ^ 2)) =O[atTop] fun x => x * log (log x) / log x ^ 4 := by
  obtain ⟨c, h₀, h₁, h⟩ := semiprime_count_asymptotic_expansion
  refine ⟨c 2, ?_⟩
  simpa [Finset.sum_range_succ, Nat.factorial, h₀, h₁] using h 3
