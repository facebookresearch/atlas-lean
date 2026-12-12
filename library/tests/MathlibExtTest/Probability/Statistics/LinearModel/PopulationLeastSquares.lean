/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquares
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn

/-!
# Tests for population least squares

Three equally likely outcomes give an uncentered predictor, a negative slope, and nonzero
minimum loss.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LinearModel
open scoped ENNReal

namespace MathlibExtTest.Probability.Statistics.LinearModel

private noncomputable abbrev law : Measure (Fin 3) := uniformOn Set.univ
private def predictor (i : Fin 3) : ℝ := i.val + 1
private def response (i : Fin 3) : ℝ := if i = 0 then 4 else if i = 1 then 0 else 2

private theorem integral_uniform (f : Fin 3 → ℝ) : law[f] = (f 0 + f 1 + f 2) / 3 := by
  have hlaw : law = (3 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 3)) := by
    ext s hs
    rw [law, uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
    norm_num
  rw [hlaw, integral_smul_measure, integral_count]
  norm_num [Fin.sum_univ_succ, smul_eq_mul, ENNReal.toReal_inv, div_eq_mul_inv]
  ring

private theorem memLp_uniform (f : Fin 3 → ℝ) : MemLp f 2 law := MemLp.of_discrete

private theorem mean_predictor : law[predictor] = 2 := by
  norm_num [integral_uniform, predictor]

private theorem mean_response : law[response] = 2 := by
  norm_num [integral_uniform, response]

private theorem variance_predictor : Var[predictor; law] = 2 / 3 := by
  rw [variance_eq_sub (memLp_uniform predictor), mean_predictor, integral_uniform]
  norm_num [predictor]

private theorem covariance_response_predictor : cov[response, predictor; law] = -2 / 3 := by
  rw [covariance_eq_sub (memLp_uniform response) (memLp_uniform predictor), mean_response,
    mean_predictor, integral_uniform]
  norm_num [Pi.mul_apply, response, predictor]

private noncomputable def loss (a b : ℝ) : ℝ :=
  ∫ i, (response i - a - b * predictor i) ^ 2 ∂law

-- Direct integration, without using the minimizer theorem.
private theorem loss_eq (a b : ℝ) : loss a b = 2 + (2 - a - 2 * b) ^ 2 + 2 / 3 * (b + 1) ^ 2 := by
  rw [loss, integral_uniform]
  norm_num [response, predictor]
  ring

example : loss 4 (-1) = 2 ∧ loss 3 (-1) = 3 ∧ loss 4 0 = 20 / 3 := by
  norm_num [loss_eq]

-- Client: the ordinary import exposes the complete minimizer characterization.
example (a b : ℝ) : IsMinOn (fun p : ℝ × ℝ ↦ loss p.1 p.2) Set.univ (a, b) ↔
    b = -1 ∧ a = 4 := by
  unfold loss
  rw [isMinOn_population_least_squares_iff (memLp_uniform response) (memLp_uniform predictor)
    (by rw [variance_predictor]; norm_num), covariance_response_predictor, variance_predictor,
    mean_response, mean_predictor]
  norm_num
  intro hb
  norm_num [hb]

end MathlibExtTest.Probability.Statistics.LinearModel
