/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MomentMembership
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Tests for the moments of a matrix and the moment membership problem -/

open Matrix

section Moments

-- Over every ring, the zeroth moment of a matrix of size `s` is `s · 1`.
example {R : Type*} [Ring R] {s : ℕ} (A : Matrix (Fin s) (Fin s) R) :
    trace (A ^ 0) = s • (1 : R) := by
  simp

-- So the zeroth moment can be split off, as a condition on the size alone.
example {R : Type*} [Ring R] {s : ℕ} (P : Set R) (A : Matrix (Fin s) (Fin s) R) :
    MomentMembership P A ↔ (s : R) ∈ P ∧ ∀ n, 1 ≤ n → trace (A ^ n) ∈ P := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun n _ ↦ h n⟩, fun ⟨h₀, h⟩ n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using h₀
  · exact h n hn

-- For size 0, every moment is 0.
example {R : Type*} [Ring R] (P : Set R) (A : Matrix (Fin 0) (Fin 0) R) :
    MomentMembership P A ↔ (0 : R) ∈ P := by
  simp [MomentMembership]

-- The first three moments of a quarter turn are 2, 0 and -2, so the first two do not decide whether
-- all of them are nonnegative.
example : ¬ MomentMembership (Set.Ici 0) (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) := fun h ↦
  absurd (h 2) (by simp [pow_two, trace_fin_two])

private def N : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]

-- The zeroth moment counts: that of the nilpotent matrix `N` is 2, and all its other moments are 0.
example : ¬ MomentMembership {0} N := fun h ↦ by
  simpa using h 0

example : MomentMembership {0, 2} N := by
  rintro (_ | _ | n)
  · simp
  · simp [N, trace_fin_two]
  · have : N ^ 2 = 0 := by decide
    simp [pow_add _ n 2, this]

end Moments

section Commutative

open MvPolynomial

-- For integer coefficients, the set underlies Mathlib's submodule of the polynomials with
-- coefficients in the submodule of nonnegative integers.
example (σ : Type*) : nonnegCoeffs σ ℤ = coeffsIn σ (AddSubmonoid.nonneg ℤ).toNatSubmodule := rfl

-- The condition is on the coefficients, not on the values: `(x - 1) ^ 2` is nonnegative at every
-- integer, but its coefficient of `x` is -2.
example : ((X 0 - 1) ^ 2 : MvPolynomial (Fin 1) ℤ) ∉ nonnegCoeffs (Fin 1) ℤ := fun h ↦ by
  have := h (.single 0 1)
  simp [sub_sq, two_mul, coeff_X_pow, coeff_one] at this
  split_ifs at this <;> omega

-- The condition is on the moments, not on the entries: the `n`-th moment of the diagonal matrix
-- with entries `x` and `-x` is `2 * x ^ n` for even `n` and 0 for odd `n`.
example : MomentMembership (nonnegCoeffs (Fin 1) ℤ) (diagonal ![X 0, -X 0]) := by
  intro n m
  rcases n.even_or_odd with hn | hn
  · simp [diagonal_pow, hn.neg_pow, coeff_X_pow]
    split_ifs <;> simp
  · simp [diagonal_pow, hn.neg_pow]

end Commutative

section Noncommutative

open FreeAlgebra

-- The order of the letters counts: in `z₀z₁ - z₁z₀` the word `z₁z₀` has the coefficient -1, while
-- in commuting variables the same expression is 0.
example : ι ℤ 0 * ι ℤ 1 - ι ℤ 1 * ι ℤ 0 ∉ nonnegCoeffs ℤ (Fin 2) := fun h ↦ by
  have hw : FreeMonoid.of (0 : Fin 2) * .of 1 ≠ .of 1 * .of 0 := fun hw ↦ by
    simpa using congrArg FreeMonoid.toList hw
  have := h (.of 1 * .of 0)
  simp [equivMonoidAlgebraFreeMonoid, hw] at this

example : (.X 0 * .X 1 - .X 1 * .X 0 : MvPolynomial (Fin 2) ℤ) ∈
    MvPolynomial.nonnegCoeffs (Fin 2) ℤ := by
  intro m
  simp [mul_comm]

-- The `n`-th moment of the diagonal matrix with entries `z₀` and `z₁` is `z₀ ^ n + z₁ ^ n`.
example : MomentMembership (nonnegCoeffs ℤ (Fin 2)) (diagonal ![ι ℤ 0, ι ℤ 1]) := by
  classical
  intro n w
  simp [diagonal_pow, equivMonoidAlgebraFreeMonoid, Finsupp.single_apply]
  split_ifs <;> simp

-- The second moment of this matrix is `-(z₀z₁ + z₁z₀)`.
example : ¬ MomentMembership (nonnegCoeffs ℤ (Fin 2)) !![0, ι ℤ 0; -ι ℤ 1, 0] := fun h ↦ by
  classical
  have := h 2 (.of 0 * .of 1)
  simp [pow_two, trace_fin_two, equivMonoidAlgebraFreeMonoid, Finsupp.single_apply] at this
  split_ifs at this <;> omega

end Noncommutative
