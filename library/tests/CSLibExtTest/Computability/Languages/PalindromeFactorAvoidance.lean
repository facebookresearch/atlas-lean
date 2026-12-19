/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PalindromeFactorAvoidance

/-! # Tests for palindromic factor avoidance -/

open Cslib.Language

variable {α : Type*}

-- The two binary problems, with positive even length stated independently of the cutoff.
example : (avoidPalindromicFactors {n | 3 ≤ n} : Language Bool).IsRegular :=
  isRegular_avoidPalindromicFactors_Ici 3

example : (avoidPalindromicFactors {n | 0 < n ∧ Even n} : Language Bool).IsRegular := by
  have h : {n : ℕ | 0 < n ∧ Even n} = {n | 2 ≤ n ∧ n % 2 = 2 % 2} := by
    ext n
    simp only [Set.mem_ofPred_eq, Nat.even_iff]
    omega
  rw [h]
  exact isRegular_avoidPalindromicFactors_parity 2

-- The empty word, including when the alphabet itself is empty.
example (S : Set ℕ) : ([] : List α) ∈ avoidPalindromicFactors S ↔ 0 ∉ S := by
  constructor
  · intro h
    exact h [] List.infix_rfl .nil
  · intro h p hi _
    simpa [List.infix_nil.mp hi] using h

example : ([] : List Empty) ∈ avoidPalindromicFactors (Set.Ici 3) := by
  intro p hi _
  simp [List.infix_nil.mp hi]

example : (avoidPalindromicFactors (Set.Ici 0) : Language α) = ⊥ := by
  ext w
  exact ⟨fun h => (h [] List.nil_infix .nil (Nat.zero_le 0)).elim, False.elim⟩

-- An odd obstruction strictly inside a word, not a palindromic prefix.
example : ([0, 1, 2, 1, 3] : List ℕ) ∉ avoidPalindromicFactors (Set.Ici 3) :=
  fun h => h [1, 2, 1] ⟨[0], [3], rfl⟩ (by decide) (by decide)

-- Length four really is needed as well as length three.
example : let w := [false, true, true, false];
    w ∈ avoidPalindromicFactors {3} ∧ w ∉ avoidPalindromicFactors (Set.Ici 3) := by
  dsimp only
  constructor
  · intro p hi hp hn
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hn
    cases a <;> cases b <;> cases c <;> revert hi hp <;> decide
  · intro h
    exact h _ List.infix_rfl (by decide) (by decide)

-- Equal letters separated by other symbols are not a length-two factor.
example : ([0, 1, 2, 1, 0] : List (Fin 3)) ∈
    avoidPalindromicFactors {n | 0 < n ∧ Even n} := by
  rw [avoidPalindromicFactors_pos_even]
  change ∀ a : Fin 3, ¬ [a, a] <:+: [0, 1, 2, 1, 0]
  decide

-- Larger cutoffs, with and without a finite alphabet assumption.
example : (avoidPalindromicFactors {n | 5 ≤ n ∧ n % 2 = 1} : Language α) =
    avoidPalindromicFactors {5} := avoidPalindromicFactors_parity 5

example [Finite α] : (avoidPalindromicFactors {n | 8 ≤ n ∧ n % 2 = 0} : Language α).IsRegular :=
  isRegular_avoidPalindromicFactors_parity 8

#print axioms Cslib.Language.avoidPalindromicFactors_parity
#print axioms Cslib.Language.avoidPalindromicFactors_Ici
#print axioms Cslib.Language.isRegular_avoidPalindromicFactors_Ici
#print axioms Cslib.Language.isRegular_avoidPalindromicFactors_parity
#print axioms Cslib.Language.avoidPalindromicFactors_pos_even
