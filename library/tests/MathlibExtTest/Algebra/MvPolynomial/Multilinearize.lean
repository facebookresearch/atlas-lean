/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.MvPolynomial.Multilinearize

/-! Tests for actual coefficient collection, cancellation, and the Boolean quotient. -/

namespace MvPolynomial

private noncomputable abbrev x : MvPolynomial (Fin 1) ℤ := X 0

example : squarefreeExponent (Finsupp.single (0 : Fin 1) 4) 0 = 1 := by
  simp [squarefreeExponent]

example : multilinearize (x ^ 2 - x) = 0 := by
  change multilinearize ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (1 + 1) - X 0) = 0
  rw [multilinearize_sub, multilinearize_X_pow_succ, multilinearize_X, sub_self]

example : multilinearize (x ^ 3 + x ^ 2) = x + x := by
  change multilinearize ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (2 + 1) + X 0 ^ (1 + 1)) = _
  rw [multilinearize_add, multilinearize_X_pow_succ, multilinearize_X_pow_succ]

-- The normalization and the degree/support bounds do not require additive inverses.
example : multilinearize ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℕ) ^ 4 + 1) = X 0 + 1 := by
  change multilinearize ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℕ) ^ (3 + 1) + 1) = _
  rw [multilinearize_add, multilinearize_X_pow_succ, multilinearize_one]

example : Ideal.Quotient.mk (booleanIdeal ℤ (Fin 1)) (x ^ 3) =
    Ideal.Quotient.mk (booleanIdeal ℤ (Fin 1)) x := by
  have h := quotient_mk_multilinearize (x ^ (2 + 1))
  change Ideal.Quotient.mk (booleanIdeal ℤ (Fin 1))
      (multilinearize ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (2 + 1))) = _ at h
  rw [multilinearize_X_pow_succ] at h
  exact h.symm

-- Squaring a projection agrees on the cube but violates the multilinearity hypothesis.
example (v : Fin 1 → Bool) : eval (fun i => bit ℤ (v i)) (x ^ 2) =
    eval (fun i => bit ℤ (v i)) x := by
  cases h : v 0 <;> simp [bit, h]

-- Multilinearization keeps the values on the cube: `x ^ 3` and `x` agree there, over `ℤ` and over
-- the semiring `ℕ`.
example (v : Fin 1 → Bool) :
    eval (fun i => bit ℤ (v i)) ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ (2 + 1)) =
      eval (fun i => bit ℤ (v i)) (X 0) := by
  rw [← eval_multilinearize v, multilinearize_X_pow_succ]

example (v : Fin 1 → Bool) :
    eval (fun i => bit ℕ (v i)) ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℕ) ^ (2 + 1)) =
      eval (fun i => bit ℕ (v i)) (X 0) := by
  rw [← eval_multilinearize v, multilinearize_X_pow_succ]

-- A product with a Boolean axiom stays within the degree bound `deg r + 2`.
example : booleanAxiom ℤ (0 : Fin 1) * X 0 ∈ restrictTotalDegree (Fin 1) ℤ 3 :=
  booleanAxiom_mul_mem_restrictTotalDegree 0 (by simp)

example : ¬ (x ^ 2).degreeOf 0 ≤ 1 := by
  rw [degreeOf_X_self_pow]
  decide

-- Unlike the motivating real-valued application, the uniqueness theorem also works over ℤ.
example (p q : MvPolynomial (Fin 2) ℤ)
    (hp : ∀ i, p.degreeOf i ≤ 1) (hq : ∀ i, q.degreeOf i ≤ 1)
    (he : ∀ v : Fin 2 → Bool, eval (fun i => bit ℤ (v i)) p = eval (fun i => bit ℤ (v i)) q) :
    p = q := multilinear_eq_of_eval_on_cube p q hp hq he

end MvPolynomial
