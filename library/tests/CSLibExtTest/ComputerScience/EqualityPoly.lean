/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.EqualityPoly
import Mathlib.Tactic.NormNum

/-!
# Tests for the multilinear equality polynomial

Concrete instances of
`MetaMathlibExt.ComputerScience.EqualityPoly.multilinear_equality_polynomial`
over two rational coordinates exercise both variable families, evaluation outside
the Boolean cube, equal and unequal Boolean vectors, nonconstant Boolean and
field-valued extensions, and every counted-table conclusion. A second table checks
that repeated weights retain their multiplicities.
-/

namespace CSLibExtTest.ComputerScience.EqualityPoly

open MetaMathlibExt.ComputerScience.EqualityPoly
open MetaMathlibExt.Complexity.KeyTheorems.Algebrization

private def r : Fin 2 → ℚ := ![2, 3]

private def a : Fin 2 → Bool := ![false, true]

private def b : Fin 2 → Bool := ![true, true]

private theorem sum_bool_two (f : (Fin 2 → Bool) → ℚ) :
    ∑ v, f v = f ![true, true] + f ![true, false] +
      (f ![false, true] + f ![false, false]) := by
  rw [← Fintype.sum_equiv (piFinTwoEquiv (fun _ => Bool)).symm
    (fun p : Bool × Bool => f ![p.1, p.2]) f (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

example : MvPolynomial.degreeOf (Sum.inl 0) (eqPoly (s := 2) (F := ℚ)) +
    MvPolynomial.degreeOf (Sum.inr 1) (eqPoly (s := 2) (F := ℚ)) ≤ 2 := by
  have h := (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).1
  exact Nat.add_le_add (h (Sum.inl 0)) (h (Sum.inr 1))

example : MvPolynomial.eval (Sum.elim r ![4, 5]) (eqPoly (s := 2) (F := ℚ)) = 253 := by
  rw [(multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.1]
  norm_num [equalityPoly, r, Fin.prod_univ_succ]

example : equalityPoly (boolVec a) (boolVec a) = (1 : ℚ) := by
  simpa using (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.1 a a

example : equalityPoly (boolVec a) (boolVec b) = (0 : ℚ) := by
  have hab : a ≠ b := by decide
  simpa [hab] using (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.1 a b

example : multilinearExt (fun v : Fin 2 → Bool => v 0) r = 2 := by
  rw [(multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.1]
  rw [sum_bool_two]
  norm_num [equalityPoly, boolVec, r, Fin.prod_univ_succ]

example : Cslib.Complexity.DecomposableLookupTables.tableMultilinearExt
    (fun v : Fin 2 → Bool => if v 0 then (7 : ℚ) else -2) r = 16 := by
  rw [(multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.2.1]
  rw [sum_bool_two]
  norm_num [equalityPoly, boolVec, r, Fin.prod_univ_succ]

example : (eqTableCounted (List.ofFn r)).1 = [2, -3, -4, 6] := by
  rw [(multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.2.2 r |>.2.2.1]
  norm_num [eqTable, eqTableStep, r, List.ofFn_succ]

example : (eqTableCounted (List.ofFn r)).1.length = 4 := by
  simpa using (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.2.2 r |>.2.1

example : (eqTableCounted (List.ofFn r)).2 = 9 ∧
    (eqTableCounted (List.ofFn r)).2 ≤ 12 := by
  constructor
  · norm_num [eqTableCounted, eqTableStepCounted, r, List.ofFn_succ]
  · simpa using (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.2.2 r |>.2.2.2

example : Finset.univ.val.map (fun v : Fin 2 → Bool => equalityPoly r (boolVec v)) =
    (↑([2, -3, -4, 6] : List ℚ) : Multiset ℚ) := by
  rw [← (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.2.2 r |>.1]
  norm_num [eqTableCounted, eqTableStepCounted, r, List.ofFn_succ]

example : Finset.univ.val.map
    (fun v : Fin 2 → Bool => equalityPoly (![1 / 2, 1 / 2] : Fin 2 → ℚ) (boolVec v)) =
    (↑([1 / 4, 1 / 4, 1 / 4, 1 / 4] : List ℚ) : Multiset ℚ) := by
  rw [← (multilinear_equality_polynomial (s := 2) (F := ℚ) (by decide)).2.2.2.2.2
    (![1 / 2, 1 / 2] : Fin 2 → ℚ) |>.1]
  norm_num [eqTableCounted, eqTableStepCounted, List.ofFn_succ]

end CSLibExtTest.ComputerScience.EqualityPoly
