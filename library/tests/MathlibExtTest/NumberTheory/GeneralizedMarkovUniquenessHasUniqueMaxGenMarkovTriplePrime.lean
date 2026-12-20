/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrime

/-!
# Tests for prime and twice-prime generalized Markov maxima

Prime maxima `5` and `13` and the twice-prime maximum `194` exercise uniqueness with
nonmaximal number witnesses. Endpoint recovery for `194` tests both endpoint orders.
The exceptional maxima `3`, `4` and `6` test the root cases.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 1.6.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrime

open MetaMathlibExt

example : HasUniqueMaxGenMarkovTriple 0 5 := by
  exact hasUniqueMaxGenMarkovTriple_prime
    (show IsGenMarkovNumber 0 5 from ⟨2, 29, by norm_num [IsGenMarkovTriple]⟩)
    (by decide : Nat.Prime 5) (Or.inl rfl)

example : HasUniqueMaxGenMarkovTriple 1 13 := by
  exact hasUniqueMaxGenMarkovTriple_prime
    (show IsGenMarkovNumber 1 13 from ⟨3, 217, by norm_num [IsGenMarkovTriple]⟩)
    (by decide : Nat.Prime 13) (Or.inl rfl)

private theorem doubled_unique : HasUniqueMaxGenMarkovTriple 0 194 := by
  exact hasUniqueMaxGenMarkovTriple_prime
    (show IsGenMarkovNumber 0 194 from ⟨5, 2897, by norm_num [IsGenMarkovTriple]⟩)
    (by decide : Nat.Prime 97) (Or.inr rfl)

example (a c : ℕ) (ht : IsGenMarkovTriple 0 a 194 c) (ha : a ≤ 194) (hc : c ≤ 194) :
    (a = 5 ∧ c = 13) ∨ (a = 13 ∧ c = 5) := by
  obtain ⟨u, v, _, _, _, huniq⟩ := doubled_unique
  have hbase := huniq 5 13 (by norm_num [IsGenMarkovTriple]) (by decide) (by decide)
  have hcand := huniq a c ht ha hc
  rcases hbase with ⟨hu, hv⟩ | ⟨hv, hu⟩ <;>
    rcases hcand with ⟨ha', hc'⟩ | ⟨hc', ha'⟩ <;> omega

example : IsGenMarkovTriple 0 13 194 5 := by
  norm_num [IsGenMarkovTriple]

example : HasUniqueMaxGenMarkovTriple 1 3 := by
  exact hasUniqueMaxGenMarkovTriple_prime
    (show IsGenMarkovNumber 1 3 from ⟨1, 13, by norm_num [IsGenMarkovTriple]⟩)
    (by decide : Nat.Prime 3) (Or.inl rfl)

example : HasUniqueMaxGenMarkovTriple 2 4 := by
  exact hasUniqueMaxGenMarkovTriple_prime
    (show IsGenMarkovNumber 2 4 from ⟨1, 25, by norm_num [IsGenMarkovTriple]⟩)
    (by decide : Nat.Prime 2) (Or.inr rfl)

example : HasUniqueMaxGenMarkovTriple 4 6 := by
  exact hasUniqueMaxGenMarkovTriple_prime
    (show IsGenMarkovNumber 4 6 from ⟨1, 61, by norm_num [IsGenMarkovTriple]⟩)
    (by decide : Nat.Prime 3) (Or.inr rfl)

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessHasUniqueMaxGenMarkovTriplePrime
