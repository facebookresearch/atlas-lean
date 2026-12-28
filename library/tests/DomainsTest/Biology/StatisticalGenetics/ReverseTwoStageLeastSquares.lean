/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.ReverseTwoStageLeastSquares
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open WantedExt.Biology.StatisticalGenetics.ReverseTwoStageLeastSquaresWanted
open MathlibExt.Probability.Statistics.LinearModel
open Matrix

-- A full-rank one-instrument design: outcome slope 3/2, followed by reverse regression on [2, 1].
example : reverseSlope (⟨![2, 1], fun _ _ => 1, ![1, 2],
    fun _ _ => 1⟩ : TwoSampleData 2 2 1) = 9 / 10 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of (fun _ _ => 1)
  have h : olsMatrix A = Matrix.of (fun _ _ => (2 : ℝ)⁻¹) := by
    rw [olsMatrix_eq A, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_subsingleton,
      Matrix.det_unique]
    ext i j
    fin_cases i
    fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  change (_ ⬝ᵥ (A *ᵥ (olsMatrix A *ᵥ _))) / _ = _
  rw [h]
  norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]

-- Fitting the constant instrument to [1, -1] explains nothing; adjustment makes R² negative.
example : adjustedRSquared (p := 1) ![1, -1] (fun _ _ => 1) = -1 := by
  norm_num [adjustedRSquared, olsEstimator, olsMatrix_eq, Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.det_unique, Matrix.adjugate_subsingleton, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.one_apply]

example : unexplainedFraction ![2, 1] ![0, 1] = 1 / 5 := by
  norm_num [unexplainedFraction, dotProduct, Fin.sum_univ_two]

-- Perfect cancellation removes the outcome-sample variance, not the exposure-sample term.
open ProbabilityTheory in
example : correctedVariance (gaussianReal 0 1) 1 (1 / 2) id (-id) 4 8 = 1 / 2 := by
  have hzero : variance (fun _ : ℝ => (0 : ℝ)) (gaussianReal 0 1) = 0 := variance_zero _
  norm_num [correctedVariance, hzero, variance_id_gaussianReal]

-- The sample sizes differ, and the two rows of the observation map are distinguishable.
example :
    let W := fun (i : Fin 2 × ℕ) (_ : Unit) => (10 * (i.1.val : ℝ) + i.2)
    let d := sampleData 1 2 1 (· + 1) (· + 2) (fun x _ => x) W ()
    d.x₁ 0 = 1 ∧ d.y₂ 1 = 13 ∧ d.Z₂ 0 0 = 10 := by
  norm_num [sampleData]
