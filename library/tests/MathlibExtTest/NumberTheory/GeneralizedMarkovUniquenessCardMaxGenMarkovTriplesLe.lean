/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessCardMaxGenMarkovTriplesLe
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Prime.Int

/-!
# Tests for the generalized Markov triple bound

The odd and even parameter cases both give exactly one triple with the chosen maximum.
A maximum with two distinct odd prime factors exercises the bound of two.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Theorem 4.20.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessCardMaxGenMarkovTriplesLe

open MetaMathlibExt Finset

open Classical in
private theorem triple_card_pos {k a b c : ℕ} (ht : IsGenMarkovTriple k a b c)
    (hac : a ≤ c) (hab : a ≤ b) (hcb : c ≤ b) :
    0 < ((range (b + 1) ×ˢ range (b + 1)).filter fun q =>
      q.1 ≤ q.2 ∧ IsGenMarkovTriple k q.1 b q.2).card := by
  exact card_pos.mpr ⟨(a, c), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_range.mpr (by omega)⟩, hac, ht⟩⟩

open Classical in
private theorem odd_parameter_count : ((range (13 + 1) ×ˢ range (13 + 1)).filter fun q =>
    q.1 ≤ q.2 ∧ IsGenMarkovTriple 1 q.1 13 q.2).card = 1 := by
  have ht : IsGenMarkovTriple 1 1 13 3 := by norm_num [IsGenMarkovTriple]
  have hp : Nat.Prime 13 := by norm_num
  have hk : Odd 1 ∧ Squarefree (3 : ℤ) ∧ Squarefree (-1 : ℤ) :=
    ⟨by decide, (by norm_num : Prime (3 : ℤ)).squarefree, isUnit_neg_one.squarefree⟩
  have hfac : ((13 : ℕ).primeFactors.filter (· ≠ 2)).card = 1 := by
    rw [hp.primeFactors, filter_singleton, ite_eq_left (by decide), card_singleton]
  have hn : 1 ≤ ((13 : ℕ).primeFactors.filter (· ≠ 2)).card := by rw [hfac]
  have hbound : ((range (13 + 1) ×ˢ range (13 + 1)).filter fun q =>
      q.1 ≤ q.2 ∧ IsGenMarkovTriple 1 q.1 13 q.2).card ≤ 1 := by
    have h := card_maxGenMarkovTriples_le (Or.inr hk) ⟨1, 3, ht⟩ (by norm_num) hn
    simpa only [hfac, Nat.sub_self, pow_zero] using h
  have hpos := triple_card_pos ht (by decide) (by decide) (by decide)
  omega

open Classical in
private theorem even_parameter_count : ((range (61 + 1) ×ˢ range (61 + 1)).filter fun q =>
    q.1 ≤ q.2 ∧ IsGenMarkovTriple 4 q.1 61 q.2).card = 1 := by
  have ht : IsGenMarkovTriple 4 1 61 6 := by norm_num [IsGenMarkovTriple]
  have hp : Nat.Prime 61 := by norm_num
  have hk : 4 ≤ 4 ∧ Even 4 ∧ Squarefree (4 / 2 + 1) ∧ Squarefree (4 / 2 - 1) :=
    ⟨by decide, by decide, (Nat.prime_iff.mp (by norm_num : Nat.Prime 3)).squarefree,
      by norm_num⟩
  have hfac : ((61 : ℕ).primeFactors.filter (· ≠ 2)).card = 1 := by
    rw [hp.primeFactors, filter_singleton, ite_eq_left (by decide), card_singleton]
  have hn : 1 ≤ ((61 : ℕ).primeFactors.filter (· ≠ 2)).card := by rw [hfac]
  have hbound : ((range (61 + 1) ×ˢ range (61 + 1)).filter fun q =>
      q.1 ≤ q.2 ∧ IsGenMarkovTriple 4 q.1 61 q.2).card ≤ 1 := by
    have h := card_maxGenMarkovTriples_le (Or.inl hk) ⟨1, 6, ht⟩ (by norm_num) hn
    simpa only [hfac, Nat.sub_self, pow_zero] using h
  have hpos := triple_card_pos ht (by decide) (by decide) (by decide)
  omega

open Classical in
private theorem odd_parameter_two_prime_count :
    ((range (217 + 1) ×ˢ range (217 + 1)).filter fun q =>
      q.1 ≤ q.2 ∧ IsGenMarkovTriple 1 q.1 217 q.2).card ≤ 2 := by
  have ht : IsGenMarkovTriple 1 3 217 13 := by norm_num [IsGenMarkovTriple]
  have hp7 : Nat.Prime 7 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hk : Odd 1 ∧ Squarefree (3 : ℤ) ∧ Squarefree (-1 : ℤ) :=
    ⟨by decide, (by norm_num : Prime (3 : ℤ)).squarefree, isUnit_neg_one.squarefree⟩
  have hfac : ((217 : ℕ).primeFactors.filter (· ≠ 2)).card = 2 := by
    rw [show (217 : ℕ) = 7 * 31 from rfl,
      Nat.primeFactors_mul (by decide) (by decide), hp7.primeFactors, hp31.primeFactors]
    decide
  have hn : 1 ≤ ((217 : ℕ).primeFactors.filter (· ≠ 2)).card := by rw [hfac]; decide
  have h := card_maxGenMarkovTriples_le (Or.inr hk) ⟨3, 13, ht⟩ (by norm_num) hn
  simpa [hfac] using h

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessCardMaxGenMarkovTriplesLe
