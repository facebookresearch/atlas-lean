/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.PublicKey.Lattice.AroraGeConstraint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

namespace Cslib.Crypto.PublicKey.Lattice.Tests

open MvPolynomial

-- With `d = 0` the product is empty and the polynomial is `T`.
example : aroraGePolynomial ℤ 0 = Polynomial.X := by
  simp [aroraGePolynomial]

-- With `d = 1` over `ZMod 5` the polynomial is `T (T + 1) (T - 1)`: it vanishes on `-1, 0, 1`
-- and not at `2`.
example : aroraGePolynomial (ZMod 5) 1 =
    Polynomial.X * ((Polynomial.X + 1) * (Polynomial.X - 1)) := by
  simp [aroraGePolynomial]

example : (aroraGePolynomial (ZMod 5) 1).eval (-1) = 0 ∧
    (aroraGePolynomial (ZMod 5) 1).eval 0 = 0 ∧ (aroraGePolynomial (ZMod 5) 1).eval 1 = 0 ∧
    (aroraGePolynomial (ZMod 5) 1).eval 2 ≠ 0 := by
  simp only [aroraGePolynomial, Finset.Icc_self, Finset.prod_singleton, Nat.cast_one,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  decide

-- For `n = 1` and `d = 0` the constraint is `a₁ (u₁ y₀ - y_{e₁})`.
private theorem constraint_one_zero (u : Fin 1 → ZMod 5) (y : (Fin 1 →₀ ℕ) → ZMod 5) :
    ∑ v ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) (2 * 0 + 1)).toFinset,
      aroraGeCoeff 0 u v * C (y v) = X 0 * C (u 0 * y 0 - y (Finsupp.single 0 1)) := by
  have h0 : (0 : Fin 1 →₀ ℕ) ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) (2 * 0 + 1)).toFinset := by
    simp
  have he : Finsupp.single (0 : Fin 1) 1 ∈
      (Finsupp.finite_of_degree_le (σ := Fin 1) (2 * 0 + 1)).toFinset := by
    simp
  simp only [aroraGeCoeff, aroraGePolynomial, Finset.Icc_eq_empty_of_lt zero_lt_one,
    Finset.prod_empty, mul_one, Polynomial.aeval_X, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, coeff_C_mul, coeff_sub, coeff_C, coeff_X, mul_sub, mul_ite, mul_zero,
    sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, h0, he, ite_true]
  simp only [C_sub, C_mul]
  ring

-- The theorem's hypothesis `y_{e_i} ≠ u_i` cannot be dropped: the true assignment
-- (`y₀ = 1`, `y_{e₁} = u₁`) makes the constraint zero.
example (u : Fin 1 → ZMod 5) (y : (Fin 1 →₀ ℕ) → ZMod 5) (hy0 : y 0 = 1)
    (hy : y (Finsupp.single 0 1) = u 0) :
    ∑ v ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) (2 * 0 + 1)).toFinset,
      aroraGeCoeff 0 u v * C (y v) = 0 := by
  rw [constraint_one_zero, hy0, hy, mul_one, sub_self, C_0, mul_zero]

-- With a wrong linear value the same constraint is nonzero, as the theorem says.
example : ∑ v ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) (2 * 1 + 1)).toFinset,
    aroraGeCoeff 1 (0 : Fin 1 → ZMod 5) v * C ((fun _ ↦ 1) v) ≠ 0 :=
  haveI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  aroraGe_linearizedConstraint_ne_zero le_rfl (by norm_num) 0 (fun _ ↦ 1) rfl ⟨0, by simp⟩

end Cslib.Crypto.PublicKey.Lattice.Tests
