/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelPrimeOmegaInfinite

/-! # Testing the infinitude theorem with distinct prime factors -/

namespace MathlibExtTest.CarmichaelPrimeOmegaInfinite

open ArithmeticFunction

-- The hypothesis alone gives examples beyond any cutoff, also when counting distinct factors.
example (hHB : ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ c : ℕ, Nat.Coprime c d →
    ∃ p : ℕ, p.Prime ∧ p ≡ c [MOD d] ∧ (p : ℝ) ≤ C * d * Real.log d ^ 2) (N : ℕ) :
    ∃ n > N, n.IsCarmichael ∧ n.primeFactors.card.Prime := by
  obtain ⟨n, ⟨hn, hp⟩, hN⟩ :=
    (MetaMathlibExt.infinite_carmichael_prime_cardFactors_of_heathBrown hHB).exists_gt N
  refine ⟨n, hN, hn, ?_⟩
  rw [← cardDistinctFactors_eq_card_primeFactors,
    (cardDistinctFactors_eq_cardFactors_iff_squarefree hn.neZero.out).mpr hn.squarefree]
  exact hp

end MathlibExtTest.CarmichaelPrimeOmegaInfinite
