/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProductsDefs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NonDivisibilityOfCyclotomicTypeProductsInstance) :
    nonDivisibilityOfCyclotomicTypeProductsDec (bitEncode i) = true ↔ WellFormed i ∧ NonDivisibilityOfCyclotomicTypeProductsFeasible i := by
  simp [nonDivisibilityOfCyclotomicTypeProductsDec, bitDecode_bitEncode]

/-- `z - 1` is not the zero polynomial. -/
private theorem X_sub_one_ne_zero : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := by
  rw [← Polynomial.C_1]
  exact Polynomial.X_sub_C_ne_zero 1

/-- `z² - 1` does not divide `z - 1`: its degree is larger. -/
private theorem yes_feasible : NonDivisibilityOfCyclotomicTypeProductsFeasible ([2], [1]) := by
  intro h
  simp only [binomialProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, pow_one] at h
  have := Polynomial.natDegree_le_of_dvd h X_sub_one_ne_zero
  rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_X_sub_C] at this
  omega

/-- `z - 1` divides `z² - 1 = (z - 1)(z + 1)`. -/
private theorem no_not_feasible : ¬ NonDivisibilityOfCyclotomicTypeProductsFeasible ([1], [2]) := by
  intro h
  apply h
  simp only [binomialProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, pow_one]
  exact ⟨Polynomial.X + 1, by ring⟩

/-- The decision problem accepts `([2], [1])`. -/
example : nonDivisibilityOfCyclotomicTypeProductsDec
    (bitEncode (([2], [1]) : NonDivisibilityOfCyclotomicTypeProductsInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, yes_feasible⟩

/-- It rejects `([1], [2])`, a well-formed instance where the product does divide. -/
example : WellFormed ([1], [2]) ∧ nonDivisibilityOfCyclotomicTypeProductsDec
    (bitEncode (([1], [2]) : NonDivisibilityOfCyclotomicTypeProductsInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [nonDivisibilityOfCyclotomicTypeProductsDec, bitDecode_bitEncode, no_not_feasible]⟩

/-- It rejects the exponent `0`: the factor `z⁰ - 1` is `0`, which divides only `0`, so the
instance is feasible, and only the requirement of positive exponents rejects it. -/
example : NonDivisibilityOfCyclotomicTypeProductsFeasible ([0], [1]) ∧
    nonDivisibilityOfCyclotomicTypeProductsDec
      (bitEncode (([0], [1]) : NonDivisibilityOfCyclotomicTypeProductsInstance)) = false := by
  have hw : ¬ WellFormed (([0], [1]) : NonDivisibilityOfCyclotomicTypeProductsInstance) := by
    unfold WellFormed; decide
  refine ⟨fun h => ?_, by
    simp [nonDivisibilityOfCyclotomicTypeProductsDec, bitDecode_bitEncode, hw]⟩
  simp only [binomialProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, pow_one, pow_zero, sub_self, zero_dvd_iff] at h
  exact X_sub_one_ne_zero h

/-- A lone continuation bit is a truncated instance encoding. -/
example : nonDivisibilityOfCyclotomicTypeProductsDec [true] = false := by
  have h : bitDecode (α := NonDivisibilityOfCyclotomicTypeProductsInstance) [true] = none := rfl
  simp [nonDivisibilityOfCyclotomicTypeProductsDec, h]

end MetaMathlibExt.Complexity.NPComplete.NonDivisibilityOfCyclotomicTypeProducts
