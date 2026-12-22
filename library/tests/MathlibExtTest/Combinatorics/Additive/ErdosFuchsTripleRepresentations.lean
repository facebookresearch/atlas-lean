/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ErdosFuchsTripleRepresentations

open MathlibExt.NumberTheory.TripleRepresentationSumErdosProblem764Wanted

private theorem count_eq_card {A : Set ℕ} {n : ℕ}
    (h : ∀ x ∈ Finset.Nat.antidiagonalTuple 3 n, ∀ i, x i ∈ A) :
    tripleRepresentations A n = (Finset.Nat.antidiagonalTuple 3 n).card := by
  unfold tripleRepresentations
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩

example : tripleRepresentations ({0} : Set ℕ) 0 = 1 := by
  rw [count_eq_card]
  · simp [Finset.Nat.antidiagonalTuple_zero_right]
  intro x hx
  rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.mem_singleton] at hx
  subst x
  simp

example : tripleRepresentations (∅ : Set ℕ) 0 = 0 := by
  simp [tripleRepresentations]

example : tripleRepresentations ({0, 1} : Set ℕ) 1 = 3 := by
  have h : Finset.Nat.antidiagonalTuple 3 1 = {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]} := by
    decide
  rw [count_eq_card]
  · rw [h]; decide
  intro x hx
  rw [h] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp [Fin.forall_fin_succ]
