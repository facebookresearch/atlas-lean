/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NotCoveringOfNonintersecting

/-! # Tests for the prime-factor bound on non-intersecting integers -/

open MathlibExt.NumberTheory.ErdosGrahamCoveringWanted

-- For n = 2 the quotient is 1, which has no prime factors.
example : ((2 : ℕ) / (2 : ℕ).minFac).primeFactors.card = 0 := by
  change (1 : ℕ).primeFactors.card = 0
  rw [Nat.primeFactors_one, Finset.card_empty]

-- Apply the public theorem at the smallest non-intersecting integer greater than one.
example : ((2 : ℕ) / (2 : ℕ).minFac).primeFactors.card < (2 : ℕ).minFac :=
  card_primeFactors_div_minFac_lt 2 (by decide) (isNonIntersecting_of_prime Nat.prime_two)

-- For n = 12 the quotient is 6 = 2 * 3, so the strict bound fails at equality.
private theorem card_eq_minFac_twelve :
    ((12 : ℕ) / (12 : ℕ).minFac).primeFactors.card = (12 : ℕ).minFac := by
  change (6 : ℕ).primeFactors.card = 2
  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  decide

example : ¬ IsNonIntersecting 12 := by
  intro h
  have hlt := card_primeFactors_div_minFac_lt 12 (by decide) h
  exact (lt_irrefl _) (card_eq_minFac_twelve ▸ hlt)
