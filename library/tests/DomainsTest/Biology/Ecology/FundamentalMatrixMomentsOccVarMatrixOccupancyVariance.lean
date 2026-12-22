/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.FundamentalMatrixMomentsOccVarMatrixOccupancyVariance
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.NormNum

/-!
# Tests for the variances of occupancy times

A two-stage chain tests deterministic occupancy of the initial stage, geometric retention,
and occupancy of a stage reached with probability one quarter.
-/

namespace DomainsTest.Biology.Ecology.FundamentalMatrixMomentsOccVarMatrixOccupancyVariance

open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
open scoped ENNReal

private noncomputable def transition : Matrix Bool Bool ℝ :=
  fun i j => if i then (if j then 1 / 2 else 1 / 4) else 0

private theorem transition_radius :
    spectralRadius ℂ (transition.map (algebraMap ℝ ℂ)) < 1 := by
  let _ : NormedRing (Matrix Bool Bool ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix Bool Bool ℂ) := Matrix.linftyOpNormedAlgebra
  have hnorm : ‖transition.map (algebraMap ℝ ℂ)‖₊ < 1 := by
    rw [Matrix.linfty_opNNNorm_def, Finset.sup_lt_iff]
    · intro i _
      cases i <;> norm_num [transition, Matrix.map_apply, Complex.norm_real]
    · exact zero_lt_one
  have hnorm' : (‖transition.map (algebraMap ℝ ℂ)‖₊ : ℝ≥0∞) < 1 := by
    exact_mod_cast hnorm
  exact (spectralRadius_le_nnNorm (𝕜 := ℂ) _).trans_lt hnorm'

private noncomputable def expectedVisits : Matrix Bool Bool ℝ :=
  fun i j => if i then (if j then 2 else 1 / 2) else (if j then 0 else 1)

private theorem fundamentalMatrix_transition : fundamentalMatrix transition = expectedVisits := by
  unfold fundamentalMatrix
  apply Matrix.inv_eq_left_inv
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, transition, expectedVisits]

example (i j : Bool) :
    (∑' l : List Bool, pathWeight transition j l * (occCount j l i : ℝ) ^ 2) -
      (∑' l : List Bool, pathWeight transition j l * (occCount j l i : ℝ)) ^ 2 =
        if i then (if j then 2 else 5 / 4) else 0 := by
  have h := occVarMatrix_occupancy_variance transition
    (by intro i j; cases i <;> cases j <;> norm_num [transition])
    (by intro j; cases j <;> norm_num [transition]) transition_radius i j
  rw [h, occVarMatrix, fundamentalMatrix_transition]
  cases i <;> cases j <;>
    norm_num [sub_mul, Matrix.diagonal_mul, Matrix.hadamard_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diag, expectedVisits]

end DomainsTest.Biology.Ecology.FundamentalMatrixMomentsOccVarMatrixOccupancyVariance
