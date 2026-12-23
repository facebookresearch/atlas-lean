/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sieve.Kuhn
import Mathlib.Tactic.NormNum

open MetaMathlibExt.KuhnSieve Finset

-- The lower prime is charged and the upper prime is not.
private theorem window35 : primeWindow 3 5 = {3} := by decide

private theorem cube_three : (27 : ℕ).factorization 3 = 3 := by
  change (3 ^ 3 : ℕ).factorization 3 = 3
  rw [(by decide : Nat.Prime 3).factorization_pow, Finsupp.single_eq_same]

-- The cube contributes three copies of 3, not just one; its weight is negative.
example : weight 3 5 27 = -(1 / 2 : ℝ) := by norm_num [weight, window35, cube_three]

-- All prime factors can equal the upper endpoint at the power boundary n = y ^ k.
example : weight 3 5 25 = 1 ∧ (25 : ℕ).primeFactorsList.length = 2 := by
  have hf := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 25)
  refine ⟨by norm_num [weight, window35, hf], ?_⟩
  change (5 ^ 2 : ℕ).primeFactorsList.length = 2
  rw [(by decide : Nat.Prime 5).primeFactorsList_pow, List.length_replicate]

-- Two indices carrying the same cube each contribute two excess occurrences.
example : squareExcess (univ : Finset Bool) (fun _ => 27) 3 5 = 4 := by
  norm_num [squareExcess, window35, cube_three]

-- For 99 = 3² · 11 below 11², the first-divisor term alone gives a false positive:
-- one distinct prime in the window, two occurrences, and three factors overall.
example : (99 : ℕ) < 11 ^ 2 ∧ (99 : ℕ).IsRough (3 - 1) ∧
    ((primeWindow 3 11).filter (· ∣ 99)).card = 1 ∧ squareExcess {99} id 3 11 = 1 ∧
    (99 : ℕ).primeFactorsList.length = 3 ∧ weight 3 11 99 = 0 := by
  have hf : ([3, 3, 11] : List ℕ).Perm (99 : ℕ).primeFactorsList :=
    Nat.primeFactorsList_unique (by decide) (by decide)
  have he (q : ℕ) : (99 : ℕ).factorization q = ([3, 3, 11] : List ℕ).count q := by
    rw [← Nat.primeFactorsList_count_eq]
    exact (hf.count_eq q).symm
  have hw : primeWindow 3 11 = {3, 5, 7} := by decide
  refine ⟨by decide, Nat.isRough_iff_primeFactorsList.mpr ⟨by decide, ?_⟩, by decide, ?_,
    hf.length_eq.symm, ?_⟩
  · intro q hq
    have := hf.mem_iff.mpr hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · norm_num [squareExcess, hw, he, List.count_cons]
  · norm_num [weight, hw, he, List.count_cons]

-- Removing the power bound can make a positive weight count an integer with too many factors.
example : weight 3 5 125 = 1 ∧ ¬ (125 : ℕ).primeFactorsList.length ≤ 2 := by
  have hf := Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 125)
  refine ⟨by norm_num [weight, window35, hf], ?_⟩
  change ¬ (5 ^ 3 : ℕ).primeFactorsList.length ≤ 2
  rw [(by decide : Nat.Prime 5).primeFactorsList_pow, List.length_replicate]
  decide

#print axioms MetaMathlibExt.KuhnSieve.sum_weight_le_card
#print axioms MetaMathlibExt.KuhnSieve.sum_weight_eq
#print axioms MetaMathlibExt.KuhnSieve.squareExcess_le
#print axioms MetaMathlibExt.KuhnSieve.card_lower_bound
#print axioms MetaMathlibExt.KuhnSieve.mem_primeWindow_ceil
#print axioms MetaMathlibExt.KuhnSieve.card_lower_bound_of_square_budget
