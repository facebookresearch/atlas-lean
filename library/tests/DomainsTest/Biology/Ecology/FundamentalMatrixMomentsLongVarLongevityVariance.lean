/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FundamentalMatrixMomentsLongVarLongevityVariance
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for the variance of longevity

Checks geometric retention with probability `1 / 2` per step in one stage, whose longevity has
variance two, and deterministic progression through two stages, whose longevity has variance zero
from either stage.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (7), doi:10.1111/1365-2656.12752, crediting H. Caswell
(2009).
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.FundamentalMatrixMomentsLongVarLongevityVariance

open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
open scoped ENNReal

private noncomputable def retention : Matrix Unit Unit ℝ := fun _ _ => 1 / 2

private theorem retention_radius :
    spectralRadius ℂ (retention.map (algebraMap ℝ ℂ)) < 1 := by
  let _ : NormedRing (Matrix Unit Unit ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix Unit Unit ℂ) := Matrix.linftyOpNormedAlgebra
  have hnorm : ‖retention.map (algebraMap ℝ ℂ)‖₊ < 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    norm_num [retention, Matrix.map_apply]
  have hnorm' : (‖retention.map (algebraMap ℝ ℂ)‖₊ : ℝ≥0∞) < 1 := by
    exact_mod_cast hnorm
  exact (spectralRadius_le_nnNorm (𝕜 := ℂ) _).trans_lt hnorm'

/-- A single living stage with retention probability one half has longevity variance two: the
longevity is geometric on `1, 2, …` with success probability one half. -/
private theorem geometric_retention_variance :
    (∑' l : List Unit, pathWeight retention () l * (longevity l : ℝ) ^ 2) -
      (∑' l : List Unit, pathWeight retention () l * (longevity l : ℝ)) ^ 2 = 2 := by
  have h := longVar_longevity_variance retention
    (by intro i j; norm_num [retention])
    (by intro j; norm_num [retention]) retention_radius ()
  let N : Matrix Unit Unit ℝ := fun _ _ => 2
  have hinv : fundamentalMatrix retention = N := by
    unfold fundamentalMatrix
    apply Matrix.inv_eq_left_inv
    ext i j
    cases i
    cases j
    rw [Matrix.mul_apply]
    norm_num [N, retention, Matrix.sub_apply, Matrix.one_apply]
  rw [h]
  simp only [longVar, longMean, hinv, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.sum_unique]
  norm_num [N]

/-- The living-stage transition from `false` to `true`, followed by absorption. -/
private def transition : Matrix Bool Bool ℝ :=
  fun i j => if i = true ∧ j = false then 1 else 0

private theorem transition_radius :
    spectralRadius ℂ (transition.map (algebraMap ℝ ℂ)) < 1 := by
  have hsquare : (transition.map (algebraMap ℝ ℂ)) ^ 2 = 0 := by
    ext i j
    cases i <;> cases j <;>
      simp [pow_two, Matrix.mul_apply, transition, Matrix.map_apply]
  have hle := spectrum.spectralRadius_pow_le (𝕜 := ℂ)
    (transition.map (algebraMap ℝ ℂ)) 2 (by norm_num)
  rw [hsquare, spectrum.spectralRadius_zero] at hle
  have hz : spectralRadius ℂ (transition.map (algebraMap ℝ ℂ)) = 0 := by
    simpa using le_antisymm hle zero_le
  rw [hz]
  exact zero_lt_one

/-- Before or after a deterministic transition, the longevity is two or one with certainty, so
its variance is zero from either stage. -/
private theorem deterministic_transition_variance :
    ∀ j, (∑' l : List Bool, pathWeight transition j l * (longevity l : ℝ) ^ 2) -
      (∑' l : List Bool, pathWeight transition j l * (longevity l : ℝ)) ^ 2 = 0 := by
  have h := longVar_longevity_variance transition
    (by intro i j; cases i <;> cases j <;> simp [transition])
    (by intro j; cases j <;> simp [transition]) transition_radius
  have hinv : fundamentalMatrix transition = 1 + transition := by
    unfold fundamentalMatrix
    apply Matrix.inv_eq_left_inv
    ext i j
    cases i <;> cases j <;>
      simp [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, transition]
  intro j
  rw [h j]
  cases j <;> norm_num [longVar, longMean, hinv, Matrix.vecMul, dotProduct, Matrix.mul_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, transition]

end DomainsTest.Biology.Ecology.FundamentalMatrixMomentsLongVarLongevityVariance
