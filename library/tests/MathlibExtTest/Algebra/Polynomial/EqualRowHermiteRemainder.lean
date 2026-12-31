/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.EqualRowHermiteRemainder

open Polynomial MetaMathlibExt

public section

example (n : ℕ+) :
    ∃ R : ℤ[X], R = polynomialWronskian ![hermite n, hermite ((n : ℕ) + 1)] ∧
      R = wronskian (hermite n) (hermite ((n : ℕ) + 1)) ∧ R.eval 0 ≠ 0 :=
  ⟨(equalRowHermiteRemainder n).1, (equalRowHermiteRemainder n).2⟩

example : (equalRowHermiteRemainder 1).1.eval 0 = 1 := by
  have h := (equalRowHermiteRemainder 1).2.2.1
  rw [h]
  simp [wronskian, hermite_succ, hermite_zero, derivative_X, derivative_sub, derivative_mul,
    eval_sub, eval_mul, eval_add, eval_X, eval_one]

example : (equalRowHermiteRemainder 2).1.eval 0 = 3 := by
  have h := (equalRowHermiteRemainder 2).2.2.1
  rw [h]
  simp [wronskian, hermite_succ, hermite_zero, derivative_X, derivative_sub, derivative_mul,
    eval_sub, eval_mul, eval_add, eval_X, eval_one]

example : (equalRowHermiteRemainder 3).1.eval 0 = 9 := by
  have h := (equalRowHermiteRemainder 3).2.2.1
  rw [h]
  simp [wronskian, hermite_succ, hermite_zero, derivative_X, derivative_sub, derivative_mul,
    eval_sub, eval_mul, eval_add, eval_X, eval_one]

end
