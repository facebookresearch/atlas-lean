/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.GaussianTiltCalibration

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Tests for case–control shift and calibration of a Gaussian log-risk score

Exercises `caseControl_shift_calibration` on concrete non-degenerate instances covering the
positive, negative and zero covariance cases.
-/

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.CaseControlCalibrationWanted
open scoped NNReal ENNReal

namespace DomainsTest.Biology.CaseControlCalibration

/-- Positive association: the case AUC exceeds one half on a standard normal score. -/
theorem auc_pos_of_pos_cov :
    (1 / 2 : ℝ) < populationAUC id (caseLaw (gaussianReal (0 : ℝ) 1) id 0 1)
      (gaussianReal (0 : ℝ) 1) := by
  have hTlaw : HasLaw id (gaussianReal (0 : ℝ) 1) (gaussianReal (0 : ℝ) 1) := HasLaw.id
  have hjoint : HasGaussianLaw (fun ω : ℝ => (id ω, id ω)) (gaussianReal (0 : ℝ) 1) := by
    have hmap := IsGaussian.hasGaussianLaw_id (μ := gaussianReal (0 : ℝ) 1) |>.map
      (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ))
    apply hmap.congr
    filter_upwards with ω
    simp [ContinuousLinearMap.prod_apply]
  have hEvar : 0 < Var[id; gaussianReal (0 : ℝ) 1] := by
    rw [variance_id_gaussianReal, NNReal.coe_one]
    norm_num
  have hc : cov[id, id; gaussianReal (0 : ℝ) 1] = 1 := by
    rw [covariance_self aemeasurable_id, variance_id_gaussianReal, NNReal.coe_one]
  have H := WantedExt.Biology.CaseControlCalibrationWanted.caseControl_shift_calibration
    (gaussianReal (0 : ℝ) 1) id id 0 1 measurable_id measurable_id hTlaw (by norm_num) hjoint
    hEvar
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c18, -, -⟩ := H
  have hpos : (0 : ℝ) < cov[id, id; gaussianReal (0 : ℝ) 1] := by
    rw [hc]
    norm_num
  exact (c18 hpos).2

/-- Negative association: the case AUC falls below one half. -/
theorem auc_neg_of_neg_cov :
    populationAUC id (caseLaw (gaussianReal (0 : ℝ) 1) (fun x : ℝ => -x) 0 1)
        (gaussianReal (0 : ℝ) 1) < (1 / 2 : ℝ) := by
  have hTlaw : HasLaw (fun x : ℝ => -x) (gaussianReal (0 : ℝ) 1) (gaussianReal (0 : ℝ) 1) := by
    have h := gaussianReal_neg (HasLaw.id (μ := gaussianReal (0 : ℝ) 1))
    rw [neg_zero] at h
    exact h
  have hjoint : HasGaussianLaw (fun ω : ℝ => (id ω, -ω)) (gaussianReal (0 : ℝ) 1) := by
    have hmap := IsGaussian.hasGaussianLaw_id (μ := gaussianReal (0 : ℝ) 1) |>.map
      (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) (-ContinuousLinearMap.id ℝ ℝ))
    apply hmap.congr
    filter_upwards with ω
    simp [ContinuousLinearMap.prod_apply]
  have hEvar : 0 < Var[id; gaussianReal (0 : ℝ) 1] := by
    rw [variance_id_gaussianReal, NNReal.coe_one]
    norm_num
  have hc : cov[id, fun x : ℝ => -x; gaussianReal (0 : ℝ) 1] = -1 := by
    have h1 : (fun x : ℝ => -x) = -id := rfl
    rw [h1, covariance_neg_right, covariance_self aemeasurable_id, variance_id_gaussianReal,
      NNReal.coe_one]
  have H := WantedExt.Biology.CaseControlCalibrationWanted.caseControl_shift_calibration
    (gaussianReal (0 : ℝ) 1) (fun x : ℝ => -x) id 0 1 (by fun_prop) measurable_id hTlaw
    (by norm_num) hjoint hEvar
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c19, -⟩ := H
  have hneg : cov[id, fun x : ℝ => -x; gaussianReal (0 : ℝ) 1] < 0 := by
    rw [hc]
    norm_num
  exact (c19 hneg).1

/-- Zero covariance: the case law of the estimated score equals its population law. -/
theorem map_eq_of_zero_cov :
    (caseLaw ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1))
      (fun z : ℝ × ℝ => z.2) 0 1).map
          (fun z : ℝ × ℝ => z.1) =
        ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)).map (fun z : ℝ × ℝ => z.1) ∧
      populationAUC (fun z : ℝ × ℝ => z.1)
          (caseLaw ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1))
            (fun z : ℝ × ℝ => z.2) 0 1)
          ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) = (1 / 2 : ℝ) := by
  have hTlaw : HasLaw (fun z : ℝ × ℝ => z.2) (gaussianReal (0 : ℝ) 1)
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) :=
    measurePreserving_snd.hasLaw
  have hG1 : HasGaussianLaw (fun z : ℝ × ℝ => z.1)
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) :=
    measurePreserving_fst.hasLaw.hasGaussianLaw
  have hG2 : HasGaussianLaw (fun z : ℝ × ℝ => z.2)
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) :=
    measurePreserving_snd.hasLaw.hasGaussianLaw
  have hindep : IndepFun (fun z : ℝ × ℝ => z.1) (fun z : ℝ × ℝ => z.2)
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) :=
    indepFun_prod₀ (X := id) (Y := id) aemeasurable_id aemeasurable_id
  have hjoint : HasGaussianLaw
      (fun ω : ℝ × ℝ => ((fun z : ℝ × ℝ => z.1) ω, (fun z : ℝ × ℝ => z.2) ω))
      ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) :=
    hindep.hasGaussianLaw hG1 hG2
  have hEvar : 0 < Var[fun z : ℝ × ℝ => z.1;
      (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)] := by
    have h := (measurePreserving_fst (μ := gaussianReal (0 : ℝ) 1)
      (ν := gaussianReal (0 : ℝ) 1)).hasLaw.variance_eq
    rw [variance_id_gaussianReal, NNReal.coe_one] at h
    have heq : (fun z : ℝ × ℝ => z.1) = Prod.fst := rfl
    rw [heq, h]
    norm_num
  have hc : cov[fun z : ℝ × ℝ => z.1, fun z : ℝ × ℝ => z.2;
      (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)] = 0 :=
    hindep.covariance_eq_zero hG1.memLp_two hG2.memLp_two
  have H := WantedExt.Biology.CaseControlCalibrationWanted.caseControl_shift_calibration
    ((gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)) (fun z : ℝ × ℝ => z.2)
    (fun z : ℝ × ℝ => z.1) 0 1 measurable_snd measurable_fst hTlaw (by norm_num) hjoint hEvar
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c20⟩ := H
  exact ⟨(c20 hc).2.1, (c20 hc).2.2.1⟩

end DomainsTest.Biology.CaseControlCalibration
