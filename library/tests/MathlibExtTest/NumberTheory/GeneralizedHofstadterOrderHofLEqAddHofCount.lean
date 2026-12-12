/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount

/-!
# Tests for the image length and letter counts of the Hofstadter word

Check the collision and surjectivity of positive iterates, and independently compute the
letter counts and successive values of the Hofstadter function on short binary prefixes.
-/

namespace MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount

open MetaMathlibExt

private theorem binary_letters : hofWord 2 0 = 2 ∧ hofWord 2 1 = 1 ∧ hofWord 2 2 = 2 ∧
    hofWord 2 3 = 2 ∧ hofWord 2 4 = 1 := by
  have h (i : ℕ) := congrArg (fun xs : List ℕ => xs[i]?) hofWord_small_values.1
  exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2,
    by simpa using h 3, by simpa using h 4⟩

-- First equality on a concrete instance.
example : hofL 2 5 = 5 + hofCount 2 (· = 2) 5 :=
  (hofL_eq_add_hofCount (by decide : 1 ≤ 2) 5).1

-- Second equality on a concrete instance.
example : hofL 2 5 = 5 + (hofstadterF 2)^[2 - 1] 5 :=
  (hofL_eq_add_hofCount (by decide : 1 ≤ 2) 5).2

-- Concrete value of `L_2(5)` via the first equality and a count computation.
example : hofL 2 5 = 8 := by
  have h := (hofL_eq_add_hofCount (by decide : 1 ≤ 2) 5).1
  obtain ⟨w₀, w₁, w₂, w₃, w₄⟩ := binary_letters
  have hc : hofCount 2 (· = 2) 5 = 3 := by
    simp [hofCount_eq_card, Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
      w₀, w₁, w₂, w₃, w₄]
  omega

-- Corollary for `k = 1`: the zeroth iterate is the identity, so `L_1(n) = 2 * n`.
example (n : ℕ) : hofL 1 n = 2 * n := by
  have h := (hofL_eq_add_hofCount (by decide : 1 ≤ 1) n).2
  simp only [Nat.sub_self, Function.iterate_zero_apply] at h
  omega

-- A positive iterate takes the same value at `1` and `2`.
example : (hofstadterF 2)^[3] 1 = (hofstadterF 2)^[3] 2 := by
  obtain ⟨h₁, h₂, _, _, _, _, _, _, _⟩ :=
    hofstadterF_iterate_basic (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
  exact h₁.trans h₂.symm

-- A positive iterate is surjective.
example (n : ℕ) : ∃ m : ℕ, (hofstadterF 1)^[2] m = n := by
  obtain ⟨_, _, _, _, _, _, _, hsurj, _⟩ :=
    hofstadterF_iterate_basic (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
  exact hsurj n

private theorem binary_F_values :
    hofstadterF 2 1 = 1 ∧ hofstadterF 2 2 = 1 ∧ hofstadterF 2 3 = 2 := by
  have h (i : ℕ) := congrArg (fun xs : List ℕ => xs[i]?) hofstadterF_small_values.1
  exact ⟨by simpa using h 1, by simpa using h 2, by simpa using h 3⟩

-- The empty prefix has no letters of either kind, and F₂ starts at zero.
example : hofstadterF 2 0 = 0 ∧ hofCount 2 (· = 1) 0 = 0 ∧ hofCount 2 (· ≠ 1) 0 = 0 := by
  simp [hofstadterF_zero, hofCount_eq_card]

-- The prefixes [2] and [2, 1] both have one non-1 letter. The next
-- letters are 1 and 2, so the first step is flat and the second rises.
example :
    (hofstadterF 2 1 = 1 - hofCount 2 (· = 1) 1 ∧ hofstadterF 2 1 = hofCount 2 (· ≠ 1) 1) ∧
    (hofstadterF 2 2 = 2 - hofCount 2 (· = 1) 2 ∧ hofstadterF 2 2 = hofCount 2 (· ≠ 1) 2) ∧
    (hofstadterF 2 2 = hofstadterF 2 1 ↔ hofWord 2 1 = 1) ∧
    (hofstadterF 2 3 ≠ hofstadterF 2 2 ∧ hofWord 2 2 ≠ 1 ∧
      hofstadterF 2 3 = hofstadterF 2 2 + 1) := by
  obtain ⟨w₀, w₁, w₂, _, _⟩ := binary_letters
  obtain ⟨f₁, f₂, f₃⟩ := binary_F_values
  simp [hofCount_eq_card, Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton,
    w₀, w₁, w₂, f₁, f₂, f₃]

example : hofstadterF 2 2 = hofCount 2 (· ≠ 1) 2 :=
  (hofstadterF_eq_hofCount_ne_one (by decide : 1 < 2) 2).2.1

end MathlibExtTest.NumberTheory.GeneralizedHofstadterOrderHofLEqAddHofCount
