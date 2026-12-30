/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SolublePrimeDivisorsLinearBoundKourovka14Problem66
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for the linear bound on the prime divisors of a finite soluble group

* The statement gives the bound with the largest number of primes dividing the order of an element.
* In a finite cyclic group the number of primes dividing the order is attained by an element, so
  the hypothesis is met with equality.
* The constants cannot be `a = 1` and `b = 0`: every element of the symmetric group on three letters
  has an order with at most one prime divisor, and two primes divide the order of the group.
-/

open MathlibExt.GroupTheory.SolublePrimeDivisorsLinearBoundKourovka14Problem66Wanted

example : ∃ a b : ℕ, ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G →
    (Nat.card G).primeFactors.card ≤ a * (⨆ g : G, (orderOf g).primeFactors.card) + b := by
  obtain ⟨a, b, h⟩ := solublePrimeCountLinearInElementPrimeCount_holds
  exact ⟨a, b, fun G _ _ hG => h G hG _ (le_ciSup (Set.finite_range _).bddAbove)⟩

example (G : Type) [Group G] [Finite G] [IsCyclic G] (m : ℕ) :
    (∀ g : G, (orderOf g).primeFactors.card ≤ m) ↔ (Nat.card G).primeFactors.card ≤ m := by
  refine ⟨fun h => ?_, fun h g => (Finset.card_le_card ?_).trans h⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    exact hg ▸ h g
  · exact Nat.primeFactors_mono (orderOf_dvd_natCard g) Nat.card_pos.ne'

example : (∀ g : Equiv.Perm (Fin 3), (orderOf g).primeFactors.card ≤ 1) ∧
    (Nat.card (Equiv.Perm (Fin 3))).primeFactors.card = 2 := by
  constructor
  · intro g
    have hg : g ^ 2 = 1 ∨ g ^ 3 = 1 := by revert g; decide
    rcases hg with hg | hg
    · exact (Finset.card_le_card (Nat.primeFactors_mono (orderOf_dvd_of_pow_eq_one hg)
        two_ne_zero)).trans (by rw [Nat.prime_two.primeFactors]; simp)
    · exact (Finset.card_le_card (Nat.primeFactors_mono (orderOf_dvd_of_pow_eq_one hg)
        three_ne_zero)).trans (by rw [Nat.prime_three.primeFactors]; simp)
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
      show Nat.factorial 3 = 2 * 3 from rfl, Nat.primeFactors_mul two_ne_zero three_ne_zero,
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
