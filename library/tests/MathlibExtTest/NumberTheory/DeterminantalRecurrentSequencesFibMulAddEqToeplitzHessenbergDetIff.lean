/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DeterminantalRecurrentSequencesFibMulAddEqToeplitzHessenbergDetIff

/-!
# Tests for Fibonacci subsequence determinant representations

The classification gives representations of `F_{n+3}` and `F_{2n}` at every positive
index, and rules out representations of `F_{n+4}` and `F_{3n+1}`.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Proposition 2
(`integers-2025-A97-prop-2`).
-/

namespace MathlibExtTest.NumberTheory
namespace DeterminantalRecurrentSequencesFibMulAddEqToeplitzHessenbergDetIff

open MetaMathlibExt

example : ∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (Nat.fib (n + 3) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) *
                d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0) := by
  simpa only [one_mul, add_zero] using
    (fib_mul_add_eq_toeplitzHessenberg_det_iff 1 3 (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)

example : ∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (Nat.fib (2 * n) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) *
                d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0) := by
  simpa only [one_mul, add_zero] using
    (fib_mul_add_eq_toeplitzHessenberg_det_iff 2 0 (by decide)).mpr (Or.inr ⟨rfl, rfl⟩)

example : ¬∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (Nat.fib (n + 4) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) *
                d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0) := by
  intro h
  have hc := (fib_mul_add_eq_toeplitzHessenberg_det_iff 1 4 (by decide)).mp
    (by simpa only [one_mul] using h)
  norm_num at hc

example : ¬∃ a b c d : ℂ, ∀ n : ℕ, 1 ≤ n →
      (Nat.fib (3 * n + 1) : ℂ) =
        Matrix.det (fun i j : Fin n =>
          if (j : ℕ) ≤ (i : ℕ) + 1 then
            (if (i : ℕ) + 1 - (j : ℕ) = 0 then a
              else (b * (((i : ℕ) + 1 - (j : ℕ) : ℕ) : ℂ) + c) *
                d ^ ((i : ℕ) + 1 - (j : ℕ)))
          else 0) := by
  intro h
  have hc := (fib_mul_add_eq_toeplitzHessenberg_det_iff 3 1 (by decide)).mp
    (by simpa only [one_mul] using h)
  norm_num at hc

end DeterminantalRecurrentSequencesFibMulAddEqToeplitzHessenbergDetIff
end MathlibExtTest.NumberTheory
