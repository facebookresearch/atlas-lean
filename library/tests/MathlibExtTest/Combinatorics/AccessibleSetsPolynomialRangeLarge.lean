/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AccessibleSetsPolynomialRangeLarge
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.NormNum

open MetaMathlibExt Polynomial

-- A four-term progression of one color with a positive square difference.
example (c : ℕ+ → Fin 3) :
    ∃ (x : Fin 4 → ℕ+) (a n : ℕ+), IsMonochromatic c x ∧
      ∀ i, (x i : ℕ) = a + i.val * (n.val ^ 2) := by
  have h := polynomial_range_large (X ^ 2) (by simp) (by simp)
  obtain ⟨x, hx, a, d, ⟨_, n, hn⟩, he⟩ := (h 3 (by decide)).2.2 c 4 (by decide)
  have hd : n.val ^ 2 = d := by
    simp at hn
    exact_mod_cast hn
  exact ⟨x, a, n, hx, by rw [hd]; exact he⟩

-- The first two inputs give a negative value and zero, so both must be skipped.
example (r : ℕ) (hr : 1 ≤ r) (c : ℕ+ → Fin r) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (x : Fin k → ℕ+) (a : ℕ+) (d : ℕ) (n : ℕ+), IsMonochromatic c x ∧
      0 < d ∧ 2 < n.val ∧ (n : ℤ) ^ 2 - 2 * n = d ∧
      ∀ i, (x i : ℕ) = a + i.val * d := by
  have h := polynomial_range_large (X ^ 2 - C 2 * X)
    (by
      rw [leadingCoeff_sub_of_degree_lt]
      · simp
      · rw [degree_mul, degree_C (by decide), degree_X, degree_X_pow]
        decide) (by simp)
  obtain ⟨x, hx, a, d, ⟨hd, n, hn⟩, he⟩ := (h r hr).2.2 c k hk
  simp at hn
  refine ⟨x, a, d, n, hx, hd, ?_, hn, he⟩
  have hp := n.pos
  by_contra! hle
  have cases : (n : ℤ) = 1 ∨ (n : ℤ) = 2 := by omega
  rcases cases with h₁ | h₂
  · rw [h₁] at hn
    norm_num at hn
  · rw [h₂] at hn
    norm_num at hn
    omega
