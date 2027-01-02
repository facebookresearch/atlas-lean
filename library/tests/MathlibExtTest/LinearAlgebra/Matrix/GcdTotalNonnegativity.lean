/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GcdTotalNonnegativity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Factors

/-!
# Tests for total nonnegativity of ordered GCD matrices

For `(8, 4, 6, 9)` the 2-adic and 3-adic exponents move in opposite directions.
Swapping the middle terms makes an ordered minor negative. A constant quadruple, on the
other hand, gives a totally nonnegative matrix with determinant zero.
-/

namespace GcdTN.Examples

open Matrix

private def good : Fin 4 → ℕ := ![8, 4, 6, 9]

example : ¬ Monotone good ∧ ¬ Antitone good := by decide

private lemma good_factors (i : Fin 4) :
    (good i).primeFactorsList = ![[2, 2, 2], [2, 2], [2, 3], [3, 3]] i := by
  fin_cases i <;> norm_num [good]

private lemma good_v2 : (fun i ↦ (good i).factorization 2) = ![3, 2, 1, 0] := by
  funext i
  rw [← Nat.primeFactorsList_count_eq, good_factors]
  decide +revert

private lemma good_v3 : (fun i ↦ (good i).factorization 3) = ![0, 0, 1, 2] := by
  funext i
  rw [← Nat.primeFactorsList_count_eq, good_factors]
  decide +revert

private lemma good_v_other {p : ℕ} (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    (fun i ↦ (good i).factorization p) = fun _ ↦ 0 := by
  funext i
  rw [← Nat.primeFactorsList_count_eq, good_factors]
  fin_cases i <;> simp [Ne.symm h₂, Ne.symm h₃]

example : ¬ Monotone (fun i ↦ (good i).factorization 2) ∧
    ¬ Antitone (fun i ↦ (good i).factorization 3) := by
  rw [good_v2, good_v3]
  decide

/-- The exponent criterion certifies ordered minors of every size. -/
private lemma good_tn : (gcdMatrix good).IsTotallyNonneg := by
  apply (Gcd.total_nonnegativity_iff (by decide) good (by decide)).2.mpr
  intro p _
  rcases eq_or_ne p 2 with rfl | h₂
  · right
    rw [good_v2]
    decide
  rcases eq_or_ne p 3 with rfl | h₃
  · left
    rw [good_v3]
    decide
  · left
    rw [good_v_other h₂ h₃]
    exact monotone_const

example {k : ℕ} {r c : Fin k → Fin 4} (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ ((gcdMatrix good).submatrix r c).det := good_tn hr hc

private lemma good_matrix :
    gcdMatrix good = !![8, 4, 2, 1; 4, 4, 2, 1; 2, 2, 6, 3; 1, 1, 3, 9] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [gcdMatrix, good]

/-- Laplace expansion checks the full determinant independently of the criterion. -/
example : (gcdMatrix good).det = 600 := by
  rw [good_matrix, det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, det_fin_three, submatrix_apply, Fin.succAbove]

example : ((gcdMatrix good).submatrix ![0, 1, 2] ![0, 1, 3]).det = 40 := by
  rw [good_matrix, det_fin_three]
  norm_num [submatrix_apply]

private def peaked : Fin 3 → ℕ := ![2, 4, 2]

private lemma peaked_v2 : (fun i ↦ (peaked i).factorization 2) = ![1, 2, 1] := by
  funext i
  rw [← Nat.primeFactorsList_count_eq]
  fin_cases i <;> norm_num [peaked]

private lemma peaked_cross_minor :
    ((gcdMatrix peaked).submatrix ![0, 1] ![1, 2]).det = -4 := by
  rw [det_fin_two]
  norm_num [submatrix_apply, gcdMatrix, peaked]

/-- The converse exponent criterion detects the peak at the middle index. -/
private lemma peaked_not_isTotallyNonneg : ¬ (gcdMatrix peaked).IsTotallyNonneg := by
  intro h
  have hp := (Gcd.total_nonnegativity_iff (by decide) peaked (by decide)).2.mp h 2 Nat.prime_two
  rw [peaked_v2] at hp
  exact (by decide : ¬ (Monotone (![1, 2, 1] : Fin 3 → ℕ) ∨ Antitone ![1, 2, 1])) hp

private def swapped : Fin 4 → ℕ := ![8, 6, 4, 9]

example : swapped = good ∘ Equiv.swap 1 2 := by
  funext i
  decide +revert

private lemma swapped_cross_minor :
    ((gcdMatrix swapped).submatrix ![0, 1] ![1, 2]).det = -20 := by
  rw [det_fin_two]
  norm_num [submatrix_apply, gcdMatrix, swapped]

example : ¬ (gcdMatrix swapped).IsTotallyNonneg := by
  intro h
  have hm := (Gcd.total_nonnegativity_iff (by decide) swapped (by decide)).1.mp h
    ![0, 1] ![1, 2] (by decide) (by decide)
  rw [swapped_cross_minor] at hm
  norm_num at hm

/-- All ordered two-by-two minors vanish, so the constant quadruple passes the criterion,
without having strictly positive minors. -/
example : (gcdMatrix (fun _ : Fin 4 ↦ 6)).IsTotallyNonneg ∧
    (gcdMatrix (fun _ : Fin 4 ↦ 6)).det = 0 := by
  constructor
  · apply (Gcd.total_nonnegativity_iff (by decide) _ (by decide)).1.mpr
    intro r c _ _
    exact (det_zero_of_row_eq (by decide : (0 : Fin 2) ≠ 1) rfl).ge
  · exact det_zero_of_row_eq (by decide : (0 : Fin 4) ≠ 1) rfl

end GcdTN.Examples
