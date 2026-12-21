/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SaturatedCellRegression
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Probability.Statistics.SaturatedCellRegression

open MathlibExt.Probability.Statistics.LinearModel ProbabilityTheory WithLp

private def cell : Fin 3 → Fin 3 := ![0, 0, 1]
private noncomputable def y : EuclideanSpace ℝ (Fin 3) := toLp 2 ![2, 4, 8]
private noncomputable def X : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i c => if cell i = c then 1 else 0

private theorem fit (b : EuclideanSpace ℝ (Fin 3)) :
    X.toEuclideanLin b = toLp 2 ![b 0, b 0, b 1] := by
  ext i
  fin_cases i <;> norm_num [X, cell, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

-- Directly compute the squared residual; the third coefficient does not occur.
private theorem residual_sq (b : EuclideanSpace ℝ (Fin 3)) :
    ‖y - X.toEuclideanLin b‖ ^ 2 = 2 + 2 * (b 0 - 3) ^ 2 + (b 1 - 8) ^ 2 := by
  rw [fit, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, y, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem minimizes_iff (b : EuclideanSpace ℝ (Fin 3)) :
    (∀ a, ‖y - X.toEuclideanLin b‖ ≤ ‖y - X.toEuclideanLin a‖) ↔ b 0 = 3 ∧ b 1 = 8 := by
  have hle (a : EuclideanSpace ℝ (Fin 3)) :
      2 ≤ ‖y - X.toEuclideanLin a‖ ^ 2 := by
    rw [residual_sq]
    nlinarith [sq_nonneg (a 0 - 3), sq_nonneg (a 1 - 8)]
  constructor
  · intro hb
    let a : EuclideanSpace ℝ (Fin 3) := toLp 2 ![3, 8, 0]
    have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hb a)
    rw [residual_sq b, residual_sq a] at h
    norm_num [a] at h
    have h0 : (b 0 - 3) ^ 2 = 0 := by nlinarith [sq_nonneg (b 0 - 3), sq_nonneg (b 1 - 8)]
    have h1 : (b 1 - 8) ^ 2 = 0 := by nlinarith [sq_nonneg (b 0 - 3), sq_nonneg (b 1 - 8)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h0), sub_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
  · rintro ⟨h0, h1⟩ a
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [residual_sq b, h0, h1] using hle a

-- Only the means 3 and 8 minimize; the common fit repeats 3 on the first cell.
example (b : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ a, ‖y - X.toEuclideanLin b‖ ≤ ‖y - X.toEuclideanLin a‖) :
    b 0 = 3 ∧ b 1 = 8 ∧ X.toEuclideanLin b = toLp 2 ![3, 3, 8] := by
  obtain ⟨h0, h1⟩ := (minimizes_iff b).mp hb
  exact ⟨h0, h1, by rw [fit, h0, h1]⟩

-- Every real value is possible for the unobserved cell, with no change in the fit.
example (r : ℝ) : ∃ b : EuclideanSpace ℝ (Fin 3),
    (∀ a, ‖y - X.toEuclideanLin b‖ ≤ ‖y - X.toEuclideanLin a‖) ∧ b 2 = r := by
  refine ⟨toLp 2 ![3, 8, r], (minimizes_iff _).mpr ?_, rfl⟩
  exact ⟨rfl, rfl⟩

-- With no observations every coefficient vector minimizes the residual norm.
example (b a : EuclideanSpace ℝ (Fin 3)) :
    let Z : Matrix (Fin 0) (Fin 3) ℝ := Matrix.of fun i _ => Fin.elim0 i
    ‖-Z.toEuclideanLin b‖ ≤ ‖-Z.toEuclideanLin a‖ := by
  intro Z
  have h : Z.toEuclideanLin b = Z.toEuclideanLin a := by
    ext i
    exact Fin.elim0 i
  rw [h]

-- Client: the independently computed minimizer recovers the two group means via the API.
example : groupMean cell (fun i => y i) 0 = 3 ∧ groupMean cell (fun i => y i) 1 = 8 := by
  let b : EuclideanSpace ℝ (Fin 3) := toLp 2 ![3, 8, -5]
  have hb := (minimizes_iff b).mpr ⟨rfl, rfl⟩
  have h := ((saturated_cell_least_squares cell y).1 b).mp hb
  exact ⟨(h 0 ⟨0, rfl⟩).symm, (h 1 ⟨2, rfl⟩).symm⟩

-- Client: prescribe the empty cell's coefficient and read the fit from the theorem.
example (r : ℝ) : ∃ b : EuclideanSpace ℝ (Fin 3),
    (∀ a, ‖y - X.toEuclideanLin b‖ ≤ ‖y - X.toEuclideanLin a‖) ∧
      b 2 = r ∧ X.toEuclideanLin b = toLp 2 ![3, 3, 8] := by
  obtain ⟨hcoeff, hfit, hexists⟩ := saturated_cell_least_squares cell y
  obtain ⟨b, hb, hempty⟩ := hexists (fun _ => r)
  have h2 : ∀ i, cell i ≠ 2 := by
    intro i
    fin_cases i <;> decide
  refine ⟨b, hb, hempty 2 h2, ?_⟩
  obtain ⟨hb0, hb1⟩ := (minimizes_iff b).mp hb
  have hm0 : groupMean cell (fun i => y i) 0 = 3 :=
    ((hcoeff b).mp hb 0 ⟨0, rfl⟩).symm.trans hb0
  have hm1 : groupMean cell (fun i => y i) 1 = 8 :=
    ((hcoeff b).mp hb 1 ⟨2, rfl⟩).symm.trans hb1
  ext i
  have hi := hfit b hb i
  fin_cases i
  · exact hi.trans hm0
  · exact hi.trans hm0
  · exact hi.trans hm1

end MathlibExtTest.Probability.Statistics.SaturatedCellRegression
