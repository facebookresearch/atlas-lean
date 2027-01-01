/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.SkipFreePassage
import Mathlib.Tactic

/-!
# Tests for spectral first-passage laws

In the particular three-step cycle below, the jump back to level zero breaks the geometric-sum
interpretation, but not the determinant identity. A repeated root with a nontrivial Jordan block
still gives two geometric waits. -/

open Finset Matrix ProbabilityTheory.SkipFree
noncomputable section

private def cycle : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0, 1, 0, 0; 0, 0, 1, 0; 1 / 2, 0, 0, 1 / 2; 0, 0, 0, 1]

private lemma cycle_rule (i j : Fin 4) : i.val + 1 < j.val → cycle i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [cycle]

private lemma cycle_abs (j : Fin 3) : cycle (Fin.last 3) j.castSucc = 0 := by
  fin_cases j <;> norm_num [cycle, Fin.last]

private lemma cycle_self : cycle (Fin.last 3) (Fin.last 3) = 1 := by decide +kernel

/-- The shortest path takes three steps and has mass $1/2$. -/
example : PowerSeries.coeff 3 (passage cycle) = 1 / 2 := by
  rw [coeff_passage_initial cycle cycle_rule cycle_abs cycle_self le_rfl]
  norm_num [ascent, cycle, Fin.prod_univ_succ]

/-- A three-step excursion back to level zero permits absorption at six, but not four or five. -/
example : PowerSeries.coeff 4 (passage cycle) = 0 ∧ PowerSeries.coeff 5 (passage cycle) = 0 ∧
    PowerSeries.coeff 6 (passage cycle) = 1 / 4 := by
  simp only [passage, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  decide +kernel

/-- A nonzero downward jump of two levels gives a nontrivial cubic denominator. -/
example : (transient cycle).charpoly = Polynomial.X ^ 3 - Polynomial.C (1 / 2 : ℚ) := by
  rw [Matrix.charpoly,Matrix.det_fin_three]
  norm_num [Matrix.charmatrix,Matrix.one_apply,Matrix.diagonal_apply,transient,cycle]
  ring

private def jordan : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2; 0, 0, 1]

private lemma jordan_factor : (transient jordan).charpoly =
    ∏ _i : Fin 2, (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) := by
  have hsq : Polynomial.C (1 / 4 : ℝ) = Polynomial.C (1 / 2 : ℝ) ^ 2 := by rw [← map_pow]; norm_num
  have hsum : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by rw [← map_add]; norm_num
  rw [Matrix.charpoly_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.trace, transient, jordan, Fin.sum_univ_succ, Fin.prod_univ_succ]
  rw [hsq]
  linear_combination Polynomial.X * hsum

/-- The non-diagonalizable transient block gives two equal factors, not a single wait. -/
example : passage jordan = PowerSeries.X ^ 2 *
    (PowerSeries.mk fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2)) ^ 2 := by
  rw [passage_eq_spectral_product jordan _ _ _ _ (fun _ ↦ (1 / 2 : ℝ)) jordan_factor]
  · norm_num [Fin.prod_univ_succ,pow_two]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [jordan]
  · intro j; fin_cases j <;> norm_num [jordan,Fin.last]
  · norm_num [jordan,Fin.last]
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_succ,jordan]

/-- The mass at the earliest possible time alone does not identify a two-state transient block. -/
example : let A : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]
    let B : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 1 / 2, 1 / 2; 0, 0, 1]
    PowerSeries.coeff 2 (passage A) = PowerSeries.coeff 2 (passage B) ∧
      PowerSeries.coeff 3 (passage A) ≠ PowerSeries.coeff 3 (passage B) := by
  simp only [passage,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mk]
  decide +kernel

/-- A missing upward step kills the entire law even though a transient root is one. -/
example : passage (n := 0) (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := by
  apply (passage_eq_zero_iff _ ?_ ?_ ?_).2
  · simp [ascent]
  · intro i j hij
    have := j.isLt
    omega
  · decide +kernel
  · decide +kernel
