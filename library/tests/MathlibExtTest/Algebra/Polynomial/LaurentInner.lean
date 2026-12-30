/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LaurentInner

/-!
# Checks for the two inner-factor conditions

A linear factor on either side makes a decomposition trivial. The square of the variable
violates the power exclusion in both conditions.
-/

open LaurentInner RatFunc
open scoped Polynomial

variable {K : Type*} [Field K]

example (p : RatFunc K) : ¬ splitsAs p p X := by
  simp [splitsAs, RatFunc.finrank_eq_max_natDegree]

example (q : RatFunc K) : ¬ splitsAs q X q := by
  simp [splitsAs, RatFunc.finrank_eq_max_natDegree]

example (a b : Kˣ) : shape (pair a b) :=
  ⟨a, b, 1, 0, 0, 1, by simp, by simp⟩

example [IsAlgClosed K] [CharZero K] :
    ¬ H1 (LaurentPolynomial.T 2 : LaurentPolynomial K) ∧
    ¬ H2 (LaurentPolynomial.T 2 : LaurentPolynomial K) := by
  let h : LaurentPolynomial K := LaurentPolynomial.T 2
  let f := LaurentPolynomial.eval₂ (RatFunc.C (K := K)) (Units.mk0 X RatFunc.X_ne_zero) h
  have he : f = X ^ 2 :=
    LaurentPolynomial.eval₂_T_n RatFunc.C (Units.mk0 (X : RatFunc K) RatFunc.X_ne_zero) 2
  have hn : ¬ ∃ k, f = C k := by
    rw [he, RatFunc.eq_C_iff, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.num_algebraMap,
      Polynomial.natDegree_X_pow]
    simp
  have outside : ¬ avoids f := by
    intro ha
    apply ha 2 (by decide)
    rw [he]
    exact IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨h₁, h₂, _⟩ := rules h hn
  exact ⟨fun a => outside (h₁.mp a).1, fun b => outside (h₂.mp b).1⟩
