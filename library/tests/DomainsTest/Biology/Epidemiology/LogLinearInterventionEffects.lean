/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LogLinearInterventionEffects

/-!
# Tests for the log-linear model of intervention effects

Two interventions with effects `log 2` and `log 3` on a baseline `R₀ = 3`: each halves or
thirds the reproduction number, together they bring it to `1/2`, the pair has joint
effectiveness `5/6`, and the control threshold puts the reproduction number below `1` with
both active but not with the first alone. Under a centred variance-1 Gaussian deviation the first
intervention's effectiveness has the unique median `1/2`, above its mean.

Source: J. M. Brauner, S. Mindermann, M. Sharma et al., *Inferring the effectiveness of
government interventions against COVID-19*, Science 371 (2021) eabd9338, Materials and methods.
-/

namespace DomainsTest.Biology.Epidemiology.LogLinearInterventionEffects

open Domains.Biology.Epidemiology.LogLinearInterventionEffects Real

/-- The effects `log 2` and `log 3` of two interventions. -/
noncomputable def effects : Fin 2 → ℝ := ![log 2, log 3]

example : effectiveness (log 2) = 1 / 2 := by
  rw [effectiveness, exp_neg, exp_log (by norm_num)]
  norm_num

/-- With both interventions active, `R = 3 · (1/2) · (1/3) = 1/2`. -/
example : reproductionNumber 3 effects (fun _ => true) = 1 / 2 := by
  rw [reproductionNumber_eq]
  simp only [effects, ite_true, mul_one, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [neg_add, exp_add, exp_neg, exp_neg, exp_log (by norm_num), exp_log (by norm_num)]
  norm_num

/-- The pair has joint effectiveness `1 - (1/2)(1/3) = 5/6`. -/
example : jointEffectiveness effects Finset.univ = 5 / 6 := by
  rw [jointEffectiveness_eq, Fin.sum_univ_two]
  simp only [effects, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [neg_add, exp_add, exp_neg, exp_neg, exp_log (by norm_num), exp_log (by norm_num)]
  norm_num

/-- Both interventions together bring `R` below `1`: `log 2 + log 3 > log 3`. -/
example :
    reproductionNumber 3 effects (fun i => decide (i ∈ (Finset.univ : Finset (Fin 2)))) < 1 := by
  rw [reproductionNumber_lt_one_iff (by norm_num), Fin.sum_univ_two]
  simp only [effects, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith [log_pos (by norm_num : (1 : ℝ) < 2)]

/-- The first intervention alone leaves `R = 3/2 ≥ 1`: `log 2 ≤ log 3`. -/
example : ¬ reproductionNumber 3 effects (fun i => decide (i ∈ ({0} : Finset (Fin 2)))) < 1 := by
  rw [reproductionNumber_lt_one_iff (by norm_num), Finset.sum_singleton]
  simp only [effects, Matrix.cons_val_zero, not_lt]
  exact log_le_log (by norm_num) (by norm_num)

/-- Under a centred Gaussian deviation of variance `1`, `1/2` is the only median of the first
intervention's effectiveness. -/
example (m : ℝ) :
    ProbabilityTheory.IsMedian
        ((ProbabilityTheory.gaussianReal 0 1).map fun z => effectiveness (log 2 + z)) m ↔
      m = 1 / 2 := by
  rw [isMedian_map_effectiveness_gaussianReal_iff, effectiveness, exp_neg, exp_log (by norm_num)]
  norm_num

/-- The mean effectiveness under a centred Gaussian deviation of variance `1` is below the
median. -/
example : ∫ z, effectiveness (log 2 + z) ∂(ProbabilityTheory.gaussianReal 0 1) <
    effectiveness (log 2) :=
  integral_effectiveness_gaussianReal_lt _ one_pos

/-- A reproduction number `4` with a gamma generation interval of shape `2` and rate `1` has
growth rate `1`. -/
example : growthRate 2 1 4 = 1 := by
  rw [growthRate, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
  norm_num

end DomainsTest.Biology.Epidemiology.LogLinearInterventionEffects
