/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FoldedWronskianCriterion
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the folded and classical Wronskian criteria

These tests use two independent polynomials over `ZMod 5` for the folded criterion and over
`ZMod 3` at the classical characteristic boundary. They also check dependent families and
empty determinants through `Polynomial.foldedWronskian_criterion`.
-/

public section

namespace MathlibExtTest.InformationTheory.FoldedWronskianCriterion

open Polynomial

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private def foldingElement : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

private theorem foldingElement_order : orderOf foldingElement = 4 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide
  · intro p hp hpd
    have hp2 : p = 2 := by
      have hpdiv : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by simpa using hpd)
      exact Nat.le_antisymm (Nat.le_of_dvd (by decide) hpdiv) hp.two_le
    subst p
    decide

private theorem degree_bound_five : ∀ j : Fin 2,
    (![1, X ^ 2] j : (ZMod 5)[X]).degree < 3 := by
  intro j
  fin_cases j <;> norm_num

private theorem degree_bound_three : ∀ j : Fin 2,
    (![1, X ^ 2] j : (ZMod 3)[X]).degree < 3 := by
  intro j
  fin_cases j <;> norm_num

private theorem monomial_family_independent {F : Type*} [Field F] :
    LinearIndependent F (![1, X ^ 2] : Fin 2 → F[X]) := by
  apply linearIndependent_fin2.2
  constructor
  · simp
  · intro a h
    have hcoeff := congrArg (fun p : F[X] => p.coeff 0) h
    simp at hcoeff

example : foldedWronskian foldingElement (![1, X ^ 2] : Fin 2 → (ZMod 5)[X]) ≠ 0 := by
  exact ((foldedWronskian_criterion _ degree_bound_five).1 foldingElement
    (by rw [foldingElement_order]; decide)).1 monomial_family_independent

example : MetaMathlibExt.polynomialWronskian (![1, X ^ 2] : Fin 2 → (ZMod 3)[X]) ≠ 0 := by
  exact ((foldedWronskian_criterion _ degree_bound_three).2 (by simp [ZMod.ringChar_zmod_n])).1
    monomial_family_independent

example : foldedWronskian foldingElement (![X, X] : Fin 2 → (ZMod 5)[X]) = 0 := by
  have hd : ∀ j : Fin 2, (![X, X] j : (ZMod 5)[X]).degree < 3 := by
    intro j
    fin_cases j <;> norm_num
  have hi : ¬ LinearIndependent (ZMod 5) (![X, X] : Fin 2 → (ZMod 5)[X]) := by
    intro h
    exact (linearIndependent_fin2.1 h).2 1 (by simp)
  exact Classical.not_not.1 fun h => hi
    (((foldedWronskian_criterion _ hd).1 foldingElement
      (by rw [foldingElement_order]; decide)).2 h)

example : MetaMathlibExt.polynomialWronskian (![X, X] : Fin 2 → (ZMod 3)[X]) = 0 := by
  have hd : ∀ j : Fin 2, (![X, X] j : (ZMod 3)[X]).degree < 3 := by
    intro j
    fin_cases j <;> norm_num
  have hi : ¬ LinearIndependent (ZMod 3) (![X, X] : Fin 2 → (ZMod 3)[X]) := by
    intro h
    exact (linearIndependent_fin2.1 h).2 1 (by simp)
  exact Classical.not_not.1 fun h => hi
    (((foldedWronskian_criterion _ hd).2 (by simp [ZMod.ringChar_zmod_n])).2 h)

example : foldedWronskian foldingElement (Fin.elim0 : Fin 0 → (ZMod 5)[X]) ≠ 0 := by
  exact ((foldedWronskian_criterion (k := 3) _ (fun j => Fin.elim0 j)).1 foldingElement
    (by rw [foldingElement_order]; decide)).1 (by simp)

example : MetaMathlibExt.polynomialWronskian (Fin.elim0 : Fin 0 → (ZMod 3)[X]) ≠ 0 := by
  exact ((foldedWronskian_criterion (k := 3) _ (fun j => Fin.elim0 j)).2
    (by simp [ZMod.ringChar_zmod_n])).1 (by simp)

end MathlibExtTest.InformationTheory.FoldedWronskianCriterion
