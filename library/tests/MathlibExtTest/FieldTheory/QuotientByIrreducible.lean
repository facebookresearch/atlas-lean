/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.QuotientByIrreducible
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for the quotient by a monic irreducible polynomial

A linear polynomial gives a field of dimension one, and `X ^ 2 + 1` over `ℚ` gives a field of
dimension two.
-/

public section

open Polynomial

/-- The quotient by a monic linear polynomial is a field of dimension one. -/
example {F : Type*} [Field F] (a : F) :
    IsField (F[X] ⧸ Ideal.span {X - C a}) ∧
      Module.finrank F (F[X] ⧸ Ideal.span {X - C a}) = 1 := by
  have h := isField_quotient_span_and_finrank_eq_natDegree (monic_X_sub_C a)
    (irreducible_of_degree_eq_one (degree_X_sub_C a))
  rwa [natDegree_X_sub_C] at h

/-- `ℚ[X] ⧸ (X ^ 2 + 1)` is a field of dimension two over `ℚ`. -/
example :
    IsField (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 1 : ℚ[X])}) ∧
      Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 1 : ℚ[X])}) = 2 := by
  have hm : (X ^ 2 + 1 : ℚ[X]).Monic := monic_X_pow_add_C 1 two_ne_zero
  have hdeg : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C
  have hirr : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
    refine (Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega)
      (by omega)).mpr ?_
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]
  have h := isField_quotient_span_and_finrank_eq_natDegree hm hirr
  rwa [hdeg] at h
