/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard

/-!
# Tests for the signature-mixture hazard model

A finite instance checks calibration, the positive and negative sides of an age lag, the
Gaussian mean formulas, and first onsets. A calibration larger than one is admissible in
this instance because the resulting probabilities are less than one.
-/

namespace DomainsTest.Biology.Epidemiology.SignatureMixtureDiseaseHazard

open Domains.Biology.Epidemiology.SignatureMixtureDiseaseHazard
open MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable def params : Parameters 1 2 2 2 1 where
  calibration := 3 / 2
  reference := fun _ => 1
  covariate := fun _ _ => 2
  prevalence d := if d = 0 then ⟨1 / 2, by constructor <;> norm_num⟩
    else ⟨1 / 3, by constructor <;> norm_num⟩
  association := fun _ _ => -1
  effectSD := 1
  loadingAmplitude := 2
  loadingLength := ⟨1, by norm_num⟩
  diseaseAmplitude := 3
  diseaseLength := ⟨2, by norm_num⟩

private theorem half_mixture (i : Fin 1) (d t : Fin 2) :
    calibratedMixture (K := 2) params.calibration (fun _ _ => 0) (fun _ _ => 0) i d t =
      3 / 4 := by
  norm_num [calibratedMixture, params, signatureWeights, Cslib.MachineLearning.softmax,
    Real.softmax, Fin.sum_univ_two, Real.sigmoid_zero]

private noncomputable def latents : CalibratedLatents 1 2 2 2 params.calibration :=
  ⟨(fun _ _ => 0, fun _ _ => 0), fun i d t => by
    change calibratedMixture (K := 2) params.calibration (fun _ _ => 0) (fun _ _ => 0) i d t ∈
      Set.Icc 0 1
    rw [half_mixture]
    constructor <;> norm_num⟩

private noncomputable def model : Laws 1 2 2 2 1 params.calibration :=
  signatureMixtureDiseaseHazardWithGaussianProcessLoadings params

example (i : Fin 1) (d t : Fin 2) : (model.conditionalHazard latents i d t : ℝ) = 3 / 4 :=
  half_mixture i d t

example : ageCovariance (T := 2) 2 1 0 1 = 4 * Real.exp (-(1 / 2)) := by
  norm_num [ageCovariance, Matrix.of_apply]

example : ageCovariance (T := 2) 2 1 1 0 = 4 * Real.exp (-(1 / 2)) := by
  norm_num [ageCovariance, Matrix.of_apply]

example (j : Fin 2) :
    (∫ x, x ∂(model.loadingPrior (fun _ => WithLp.toLp 2 (fun _ => 3)) 0 0 :
      Measure (GridVector 2))) j = 7 := by
  norm_num [model, signatureMixtureDiseaseHazardWithGaussianProcessLoadings, gaussian, params]

example (j : Fin 2) :
    (∫ x, x ∂(model.diseasePrior 0 0 : Measure (GridVector 2))) j = -1 := by
  norm_num [model, signatureMixtureDiseaseHazardWithGaussianProcessLoadings, gaussian, params]

example (j : Fin 2) :
    (∫ x, x ∂(model.diseasePrior 0 1 : Measure (GridVector 2))) j = Real.log (1 / 2) - 1 := by
  norm_num [model, signatureMixtureDiseaseHazardWithGaussianProcessLoadings, gaussian, params,
    sub_eq_add_neg]

example : firstOnset (T := 2) (fun _ => true) = 0 := by decide

example : firstOnset (T := 2) (fun t => t == 1) = 1 := by decide

example : firstOnset (T := 2) (fun _ => false) = 2 := by decide

private noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

-- A second-age onset means no first-age onset followed by a success.
example : (diseaseOnsetLaw (fun _ : Fin 2 => threeQuarters) : Measure (Fin 3)).real {1} =
    3 / 16 := by
  let sides (t : Fin 2) : Set Bool := if t = 0 then {false} else {true}
  have hevent : (firstOnset (T := 2)) ⁻¹' {1} = Set.univ.pi sides := by
    ext trials
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, true_implies]
    rw [Fin.forall_fin_two]
    have hgrid : List.finRange 2 = [0, 1] := by decide
    cases h₀ : trials 0 <;> cases h₁ : trials 1 <;>
      simp [firstOnset, hgrid, sides, h₀, h₁]
  change ((Measure.pi fun _ : Fin 2 => bernoulliMeasure true false threeQuarters).map
    firstOnset).real {1} = _
  rw [Measure.real_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    hevent, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  simp only [sides, ite_eq_left rfl, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
    ← Measure.real_def]
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide)
      (by decide),
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by decide)
      (by decide)]
  norm_num [threeQuarters]

example : (model.conditionalOnsets latents 0 : Measure (Fin 2 → Fin 3)) Set.univ = 1 :=
  measure_univ

end DomainsTest.Biology.Epidemiology.SignatureMixtureDiseaseHazard
