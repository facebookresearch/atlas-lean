/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JacobiMonicCoefficient
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

#print axioms FiniteField.jacobi_monic_coefficient
#check FiniteField.jacobi_monic_coefficient
#print axioms FiniteField.jacobi_monic_coefficient_subtype

open FiniteField Polynomial

example {K : Type*} [Field K] [Fintype K] (χ φ : MulChar K ℂ) (h : χ ≠ 1) :
    let e := (monicEquivDegreeLT (R := K) 3).trans (degreeLTEquiv K 3).toEquiv
    letI := Fintype.ofEquiv (Fin 3 → K) e.symm
    (∑ A : {P : K[X] // P.Monic ∧ P.natDegree = 3}, χ (A.val.eval 0) * φ (A.val.eval 1))
      = 0 := by
  simpa using jacobi_monic_coefficient_subtype χ φ (Or.inl h) 3

/-- Degree two vanishes when only the right character is nontrivial. -/
example {K : Type*} [Field K] [Fintype K] (χ φ : MulChar K ℂ) (h : φ ≠ 1) :
    let e := (monicEquivDegreeLT (R := K) 2).trans (degreeLTEquiv K 2).toEquiv
    letI := Fintype.ofEquiv (Fin 2 → K) e.symm
    (∑ A : {P : K[X] // P.Monic ∧ P.natDegree = 2}, χ (A.val.eval 0) * φ (A.val.eval 1))
      = 0 := by
  simpa using jacobi_monic_coefficient_subtype χ φ (Or.inr h) 2

/-- The quadratic character of `𝔽₃`, with complex values. -/
private noncomputable abbrev q3 : MulChar (ZMod 3) ℂ :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

private lemma q3_vals : q3 0 = 0 ∧ q3 1 = 1 ∧ q3 2 = -1 := by
  refine ⟨by simp, by simp, ?_⟩
  change ((quadraticChar (ZMod 3) 2 : ℤ) : ℂ) = -1
  rw [show (quadraticChar (ZMod 3)) 2 = -1 by decide]; simp

private lemma one3_vals : (1 : MulChar (ZMod 3) ℂ) 0 = 0 ∧ (1 : MulChar (ZMod 3) ℂ) 1 = 1 ∧
    (1 : MulChar (ZMod 3) ℂ) 2 = 1 :=
  ⟨MulChar.map_zero _, by simp, MulChar.one_apply ⟨⟨2, 2, by decide, by decide⟩, rfl⟩⟩

private lemma sum3 (g : ZMod 3 → ℂ) : ∑ a, g a = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

private lemma q3_ne_one : q3 ≠ 1 := fun h => by
  have := congrArg (· 2) h
  simp only [q3_vals.2.2, one3_vals.2.2] at this
  norm_num at this

private lemma sub3 : (-1 : ZMod 3) = 2 ∧ (1 : ZMod 3) - 0 = 1 ∧ (1 : ZMod 3) - 1 = 0 ∧
    (1 : ZMod 3) - 2 = 2 := by decide

/-- Over `𝔽₃`, the sign on the first character matters in degree one: with the quadratic
character first and the trivial character second the coefficient is `1`. -/
example :
    let e := (monicEquivDegreeLT (R := ZMod 3) 1).trans (degreeLTEquiv (ZMod 3) 1).toEquiv
    letI := Fintype.ofEquiv (Fin 1 → ZMod 3) e.symm
    (∑ A : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = 1},
      q3 (A.val.eval 0) * (1 : MulChar (ZMod 3) ℂ) (A.val.eval 1)) = 1 := by
  have J : q3 (-1) * jacobiSum q3 1 = 1 := by
    rw [jacobiSum, sum3, sub3.1, sub3.2.1, sub3.2.2.1, sub3.2.2.2, q3_vals.1, q3_vals.2.1,
      q3_vals.2.2, one3_vals.1, one3_vals.2.1, one3_vals.2.2]; norm_num
  have H := jacobi_monic_coefficient_subtype q3 1 (Or.inl q3_ne_one) 1
  simp only [one_ne_zero, ite_false, ite_true, J] at H
  exact H

/-- Swapping the two characters of the previous example changes the coefficient to `-1`. -/
example :
    let e := (monicEquivDegreeLT (R := ZMod 3) 1).trans (degreeLTEquiv (ZMod 3) 1).toEquiv
    letI := Fintype.ofEquiv (Fin 1 → ZMod 3) e.symm
    (∑ A : {P : (ZMod 3)[X] // P.Monic ∧ P.natDegree = 1},
      (1 : MulChar (ZMod 3) ℂ) (A.val.eval 0) * q3 (A.val.eval 1)) = -1 := by
  have J : (1 : MulChar (ZMod 3) ℂ) (-1) * jacobiSum 1 q3 = -1 := by
    rw [jacobiSum, sum3, sub3.1, sub3.2.1, sub3.2.2.1, sub3.2.2.2, q3_vals.1, q3_vals.2.1,
      q3_vals.2.2, one3_vals.1, one3_vals.2.1, one3_vals.2.2]; norm_num
  have H := jacobi_monic_coefficient_subtype 1 q3 (Or.inr q3_ne_one) 1
  simp only [one_ne_zero, ite_false, ite_true, J] at H
  exact H
