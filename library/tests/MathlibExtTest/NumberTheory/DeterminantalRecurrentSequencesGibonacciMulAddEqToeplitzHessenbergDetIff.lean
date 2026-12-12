/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesGibonacciMulAddEqToeplitzHessenbergDetIff

/-!
# Tests for shifted Gibonacci determinant representations

The Fibonacci seeds give two admissible real multipliers and exclude another nonzero
multiplier. The seeds `1, 0` give representations for both nonreal square roots.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 2
(`integers-2025-A97-thm-2`).
-/

namespace MathlibExtTest.NumberTheory
namespace DeterminantalRecurrentSequencesGibonacciMulAddEqToeplitzHessenbergDetIff

open MetaMathlibExt

private def Represented (y z : ℤ) (m : ℕ) (k : ℂ) : Prop :=
  ∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
    k * (gibonacciNumber y z (n + m) : ℂ) =
      Matrix.det (fun i j : Fin n =>
        if (j : ℕ) ≤ (i : ℕ) + 1 then
          (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
            else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) * d ^ ((i : ℕ) + 1 - (j : ℕ)))
        else 0)

private lemma fibonacci_multipliers (k : ℂ) (hk : k ≠ 0) :
    Represented 0 1 3 k ↔ k = 1 ∨ k = 5 / 9 := by
  have h := gibonacci_mul_add_eq_toeplitzHessenberg_det_iff 0 1 (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) 3 (by norm_num) k hk
  change Represented 0 1 3 k ↔ _ at h
  norm_num [gibonacciNumber] at h
  exact h

example : Represented 0 1 3 1 :=
  (fibonacci_multipliers 1 one_ne_zero).mpr (Or.inl rfl)

example : Represented 0 1 3 (5 / 9) :=
  (fibonacci_multipliers (5 / 9) (by norm_num)).mpr (Or.inr rfl)

example : ¬Represented 0 1 3 2 := by
  rw [fibonacci_multipliers 2 (by norm_num)]
  norm_num

example : Represented 1 0 3 (1 + Complex.I / 2) ∧
    Represented 1 0 3 (1 - Complex.I / 2) := by
  constructor
  · apply (gibonacci_mul_add_eq_toeplitzHessenberg_det_iff 1 0 (by norm_num) (by norm_num)
      (Or.inl (by norm_num)) 3 (by norm_num) (1 + Complex.I / 2)
      (by norm_num [Complex.ext_iff])).mpr
    refine ⟨Complex.I, ?_, ?_⟩
    · norm_num [gibonacciNumber]
    · norm_num [gibonacciNumber]
      ring
  · apply (gibonacci_mul_add_eq_toeplitzHessenberg_det_iff 1 0 (by norm_num) (by norm_num)
      (Or.inl (by norm_num)) 3 (by norm_num) (1 - Complex.I / 2)
      (by norm_num [Complex.ext_iff])).mpr
    refine ⟨-Complex.I, ?_, ?_⟩
    · norm_num [gibonacciNumber]
    · norm_num [gibonacciNumber]
      ring

end DeterminantalRecurrentSequencesGibonacciMulAddEqToeplitzHessenbergDetIff
end MathlibExtTest.NumberTheory
