/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPA005773ZeroDensity
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the zero density of OEIS A005773 modulo a prime

The prime three exercises the vanishing-digit branch. The prime five exercises
both signed digit counts and the density formula, attaining its lower bound.
The prime thirteen gives a density strictly greater than the lower bound.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 8.
-/

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPA005773ZeroDensity

example : ({n | a005773 n ≡ 0 [ZMOD 3]} : Set ℕ).HasDensity 1 := by
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  exact (a005773_zero_density 3 Nat.prime_three).1
    ⟨2, by norm_num, by rw [h2]; decide⟩

example : ({n | a005773 n ≡ 0 [ZMOD (5 : ℕ)]} : Set ℕ).HasDensity (1 / 4) ∧
    (1 : ℝ) / 4 = 1 / ((5 - 1 : ℕ) : ℝ) := by
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  have h3 : centralTrinomial 1 1 3 = 7 := by
    simpa using congrArg (fun l : List ℤ => l[3]!) centralTrinomial_one_one_values
  have h4 : centralTrinomial 1 1 4 = 19 := by
    simpa using congrArg (fun l : List ℤ => l[4]!) centralTrinomial_one_one_values
  have hT : ∀ r < 5, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD (5 : ℕ)]) := by
    intro r hr
    interval_cases r <;> simp [h0, h1, h2, h3, h4, Int.ModEq]
  have h := ((a005773_zero_density 5 Nat.prime_five).2 hT (by norm_num)).1
  have hrange : Finset.range (5 - 1) = {0, 1, 2, 3} := by decide
  have hN₁ : ((Finset.range (5 - 1)).filter (fun m =>
      centralTrinomial 1 1 m ≡
        -(centralTrinomial 1 1 (5 - 1) * centralTrinomial 1 1 (m + 1)) [ZMOD (5 : ℕ)])) = {0} := by
    simp only [hrange, Finset.filter_insert, Finset.filter_singleton, Nat.reduceSub,
      Nat.reduceAdd, h0, h1, h2, h3, h4]
    norm_num [Int.ModEq]
  have hN₂ : ((Finset.range (5 - 1)).filter (fun m =>
      centralTrinomial 1 1 m ≡ -centralTrinomial 1 1 (m + 1) [ZMOD (5 : ℕ)])) = {2} := by
    simp only [hrange, Finset.filter_insert, Finset.filter_singleton, Nat.reduceSub,
      Nat.reduceAdd, h0, h1, h2, h3, h4]
    norm_num [Int.ModEq]
  rw [hN₁, hN₂] at h
  norm_num at h
  exact ⟨h, by norm_num⟩

example : ({n | a005773 n ≡ 0 [ZMOD 13]} : Set ℕ).HasDensity (1 / 6) ∧
    (1 : ℝ) / ((13 - 1 : ℕ) : ℝ) < 1 / 6 := by
  have h0 : centralTrinomial 1 1 0 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[0]!) centralTrinomial_one_one_values
  have h1 : centralTrinomial 1 1 1 = 1 := by
    simpa using congrArg (fun l : List ℤ => l[1]!) centralTrinomial_one_one_values
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  have h3 : centralTrinomial 1 1 3 = 7 := by
    simpa using congrArg (fun l : List ℤ => l[3]!) centralTrinomial_one_one_values
  have h4 : centralTrinomial 1 1 4 = 19 := by
    simpa using congrArg (fun l : List ℤ => l[4]!) centralTrinomial_one_one_values
  have h5 : centralTrinomial 1 1 5 = 51 := by
    have h := centralTrinomial_recurrence 1 1 3
    norm_num [h3, h4] at h
    omega
  have h6 : centralTrinomial 1 1 6 = 141 := by
    have h := centralTrinomial_recurrence 1 1 4
    norm_num [h4, h5] at h
    omega
  have h7 : centralTrinomial 1 1 7 = 393 := by
    have h := centralTrinomial_recurrence 1 1 5
    norm_num [h5, h6] at h
    omega
  have h8 : centralTrinomial 1 1 8 = 1107 := by
    have h := centralTrinomial_recurrence 1 1 6
    norm_num [h6, h7] at h
    omega
  have h9 : centralTrinomial 1 1 9 = 3139 := by
    have h := centralTrinomial_recurrence 1 1 7
    norm_num [h7, h8] at h
    omega
  have h10 : centralTrinomial 1 1 10 = 8953 := by
    have h := centralTrinomial_recurrence 1 1 8
    norm_num [h8, h9] at h
    omega
  have h11 : centralTrinomial 1 1 11 = 25653 := by
    have h := centralTrinomial_recurrence 1 1 9
    norm_num [h9, h10] at h
    omega
  have h12 : centralTrinomial 1 1 12 = 73789 := by
    have h := centralTrinomial_recurrence 1 1 10
    norm_num [h10, h11] at h
    omega
  have hT : ∀ r < 13, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD 13]) := by
    intro r hr
    interval_cases r <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Int.ModEq]
  have h := ((a005773_zero_density 13 (by decide)).2 hT (by norm_num)).1
  have hrange : Finset.range (13 - 1) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
  simp only [hrange, Finset.filter_insert, Finset.filter_singleton, Nat.reduceSub,
    Nat.reduceAdd, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at h
  norm_num [Int.ModEq] at h
  exact ⟨h, by norm_num⟩

end MathlibExtTest.Combinatorics.Enumerative.GeneralizedMotzkinModPA005773ZeroDensity
