/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.JSetArithmeticProgression

open MetaMathlibExt

-- At length one only the starting point is constrained; the positive difference is arbitrary.
example {A : Set ℕ+} (hA : IsJSet A) : IsJSet {p : ℕ+ × ℕ+ | p.1 ∈ A} := by
  simpa using hA.arithmeticProgressions_pnat 0

-- A concrete two-term progression, but not a three-term one: the last index is included.
private def sample : Set ℕ+ := {1, 3}

example : (∀ i ≤ 1, (· + (2 : ℕ+))^[i] 1 ∈ sample) ∧
    ¬ (∀ i ≤ 2, (· + (2 : ℕ+))^[i] 1 ∈ sample) := by
  constructor
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    have hlast := h 2 le_rfl
    change (5 : ℕ+) = 1 ∨ (5 : ℕ+) = 3 at hlast
    exact (by decide : ¬ ((5 : ℕ+) = 1 ∨ (5 : ℕ+) = 3)) hlast

-- A proper J-set, not just the whole semigroup: shifting a nonempty sample by two
-- always puts it above one. One application tests every term through the endpoint.
example (k : ℕ) : IsJSet {p : ℕ+ × ℕ+ | ∀ i ≤ k, 1 < (· + p.2)^[i] p.1} := by
  have h : IsJSet {a : ℕ+ | 1 < a} := by
    intro F
    refine ⟨2, [0], List.nodup_singleton _, List.cons_ne_nil _ _, ?_⟩
    intro f _
    change 1 < 2 + ((f 0 : ℕ+) : ℕ)
    omega
  exact h.arithmeticProgressions_pnat k
