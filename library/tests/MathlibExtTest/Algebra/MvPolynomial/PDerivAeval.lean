/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import MathlibExt.Algebra.MvPolynomial.PDerivAeval

set_option linter.privateModule false

open MvPolynomial
open scoped BigOperators

private noncomputable def substitution : Fin 2 → MvPolynomial (Fin 1) ℤ :=
  ![X 0 ^ 2, X 0 + 1]

private theorem derivative_of_product_substitution :
    pderiv 0 (aeval (R := ℤ) substitution (X 0 * X 1)) =
      2 * X 0 * (X 0 + 1) + X 0 ^ 2 := by
  rw [pderiv_aeval]
  simp [substitution, Fin.sum_univ_two, Pi.single_apply, map_add,
    add_comm, mul_comm, mul_left_comm]

private theorem derivative_strictly_lowers_degree :
    (pderiv 0 (X 0 ^ 2 : MvPolynomial (Fin 1) ℕ)).totalDegree <
      (X 0 ^ 2 : MvPolynomial (Fin 1) ℕ).totalDegree := by
  apply totalDegree_pderiv_lt
  simp [X_ne_zero]

private theorem zero_gradient_over_integers (p : MvPolynomial (Fin 2) ℤ)
    (h₀ : pderiv 0 p = 0) (h₁ : pderiv 1 p = 0) (x : Fin 2 → ℤ) :
    eval x p = p.coeff 0 := by
  have h : ∀ i, pderiv i p = 0 := Fin.forall_fin_two.mpr ⟨h₀, h₁⟩
  calc
    eval x p = eval x (C (p.coeff 0)) := congrArg (eval x) ((pderiv_all_eq_zero_iff p).mp h)
    _ = p.coeff 0 := eval_C (p.coeff 0)

private theorem constant_has_zero_gradient (a : ℤ) (i : Fin 2) :
    pderiv i (C a) = 0 :=
  (pderiv_all_eq_zero_iff (C a)).mpr (congrArg C (coeff_zero_C a).symm) i

private theorem degree_drop_requires_nonzero_derivative :
    ¬ (pderiv 0 (C 1 : MvPolynomial (Fin 1) ℕ)).totalDegree <
      (C 1 : MvPolynomial (Fin 1) ℕ).totalDegree := by
  simp

private theorem zero_gradient_does_not_imply_constant_in_char_two :
    let p : MvPolynomial (Fin 1) (ZMod 2) := X 0 ^ 2
    (∀ i, pderiv i p = 0) ∧ p ≠ C (p.coeff 0) := by
  dsimp
  constructor
  · intro i
    have h : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
      rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin 1) (ZMod 2)) 2,
        show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, map_zero]
    rw [pderiv_pow, Nat.cast_ofNat, h, zero_mul, zero_mul]
  · intro h
    have he := congrArg (fun q : MvPolynomial (Fin 1) (ZMod 2) => q.coeff (Finsupp.single 0 2)) h
    have hm : (Finsupp.single (0 : Fin 1) 2 : Fin 1 →₀ ℕ) ≠ 0 := by
      simp [Finsupp.single_eq_zero]
    simp only [coeff_X_pow, coeff_C, if_neg hm, ite_true, one_ne_zero] at he
