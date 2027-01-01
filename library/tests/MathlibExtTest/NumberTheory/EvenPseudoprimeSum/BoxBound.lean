/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenPseudoprimeSum.BoxBound

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

example : (∏ p ∈ ({2, 5} : Finset ℕ), (p : ℝ) / (p - 1)) ≤
    2 * (1 + ∑ p ∈ ({2, 5} : Finset ℕ), log p / (p - 1)) := by
  exact product_bound (by simp [Nat.prime_two]; decide)

example : log (6 : ℕ) = ∑ p ∈ ({2, 3, 5} : Finset ℕ), (Nat.factorization 6 p : ℝ) * log p := by
  apply log_expand
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have d : p ∣ 2 * 3 := Nat.dvd_of_mem_primeFactors hp
  rcases h.dvd_mul.mp d with h₂ | h₃
  · simp [(Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp h₂]
  simp [(Nat.prime_dvd_prime_iff_eq h Nat.prime_three).mp h₃]

end MathlibExt.NumberTheory.EvenPseudoprimeSum
