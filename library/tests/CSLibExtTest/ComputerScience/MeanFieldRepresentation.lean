/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MeanFieldRepresentation
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests of the mean-field risk representation

Two input-label pairs and two distinct parameter masses give nonzero feature and label moments,
a nonzero interaction, and strict squared-loss convexity at the midpoint.
-/

@[expose] public section

open MeasureTheory CSLibExt.MachineLearning.NeuralNetworks
open scoped ENNReal

namespace CSLibExtTest.ComputerScience.MeanFieldRepresentation

private def feature (p : ℝ × ℝ) : ℝ := p.1 * p.2

private noncomputable def data : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (-1, -1) +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac (1, 1)

private lemma data_probability : IsProbabilityMeasure data := by
  constructor
  simp only [data, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma data_integral (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂data) = (1 / 2 : ℝ) * f (-1, -1) + (1 / 2 : ℝ) * f (1, 1) := by
  have h₁ : Integrable f (Measure.dirac (-1, -1)) := integrable_dirac (by simp)
  have h₂ : Integrable f (Measure.dirac (1, 1)) := integrable_dirac (by simp)
  rw [data, integral_add_measure (h₁.smul_measure (by simp)) (h₂.smul_measure (by simp))]
  norm_num [integral_smul_measure]

private lemma data_label : (∫⁻ z, ‖z.2‖ₑ ^ 2 ∂data) < ∞ := by
  norm_num [data, lintegral_add_measure]

private lemma data_feature (θ : ℝ) : meanFieldFeatureMoment feature data θ = ‖θ‖ₑ ^ 2 := by
  simp only [meanFieldFeatureMoment, data, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, feature, mul_neg_one, mul_one, eNorm_neg, smul_eq_mul]
  rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma point_admissible (θ : ℝ) :
    IsMeanFieldAdmissible feature data (Measure.dirac θ) := by
  refine ⟨inferInstance, ?_⟩
  simp only [lintegral_dirac, data_feature]
  exact ENNReal.pow_lt_top (by simp)

private lemma feature_measurable : Measurable feature := by
  exact measurable_fst.mul measurable_snd

example (θ θ' : ℝ) :
    meanFieldInteraction feature data θ θ' = meanFieldInteraction feature data θ' θ := by
  exact (meanField_representation feature feature_measurable data
    data_probability data_label).1 θ θ'

example : Integrable (fun z : ℝ × ℝ ↦ z.2 * feature (2, z.1)) data := by
  apply (meanField_representation feature feature_measurable data data_probability data_label).2.1
  rw [data_feature]
  norm_num

example : Integrable (fun z : ℝ × ℝ ↦ feature (2, z.1) * feature (-3, z.1)) data := by
  apply (meanField_representation feature feature_measurable data data_probability data_label).2.2.1
  all_goals rw [data_feature]; norm_num

example :
    IsMeanFieldRepresentation feature (data.map Prod.fst)
      (meanFieldNetwork feature (Measure.dirac (-1))) (Measure.dirac (-1)) ∧
    Integrable (fun z ↦ (meanFieldNetwork feature (Measure.dirac (-1)) z.1 - z.2) ^ 2) data ∧
    Integrable (meanFieldPotential feature data) (Measure.dirac (-1)) ∧
    Integrable (fun p : ℝ × ℝ ↦ meanFieldInteraction feature data p.1 p.2)
      ((Measure.dirac (-1)).prod (Measure.dirac (-1))) ∧
    Integrable (fun θ ↦ ∫ θ', meanFieldInteraction feature data θ θ' ∂Measure.dirac (-1))
      (Measure.dirac (-1)) ∧
    meanFieldRisk feature data (Measure.dirac (-1)) =
      (1 / 2 : ℝ) * (∫ z, z.2 ^ 2 ∂data) +
        (∫ θ, meanFieldPotential feature data θ ∂Measure.dirac (-1)) +
        (1 / 2 : ℝ) * ∫ θ, ∫ θ', meanFieldInteraction feature data θ θ'
          ∂Measure.dirac (-1) ∂Measure.dirac (-1) := by
  exact (meanField_representation feature feature_measurable data
    data_probability data_label).2.2.2.1
    (Measure.dirac (-1)) (point_admissible (-1))

private noncomputable def midpoint : Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac 1 +
    ENNReal.ofReal (1 - (1 / 2 : ℝ)) • Measure.dirac (-1)

example : IsMeanFieldAdmissible feature data midpoint ∧
    meanFieldRisk feature data midpoint ≤
      (1 / 2 : ℝ) * meanFieldRisk feature data (Measure.dirac 1) +
        (1 - (1 / 2 : ℝ)) * meanFieldRisk feature data (Measure.dirac (-1)) := by
  exact (meanField_representation feature feature_measurable data
    data_probability data_label).2.2.2.2
    (Measure.dirac 1) (Measure.dirac (-1)) (point_admissible 1) (point_admissible (-1))
    (1 / 2) (by norm_num [Set.mem_Icc])

example : meanFieldPotential feature data 2 = -2 ∧
    meanFieldInteraction feature data 2 (-3) = -6 := by
  norm_num [meanFieldPotential, meanFieldInteraction, data_integral, feature]

example : meanFieldRisk feature data (Measure.dirac 1) = 0 ∧
    meanFieldRisk feature data (Measure.dirac (-1)) = 2 := by
  norm_num [meanFieldRisk, data_integral, meanFieldNetwork, feature]

private lemma midpoint_network (x : ℝ) : meanFieldNetwork feature midpoint x = 0 := by
  have h₁ : Integrable (fun θ : ℝ ↦ feature (θ, x)) (Measure.dirac 1) :=
    integrable_dirac (by simp)
  have h₂ : Integrable (fun θ : ℝ ↦ feature (θ, x)) (Measure.dirac (-1)) :=
    integrable_dirac (by simp)
  rw [meanFieldNetwork, midpoint,
    integral_add_measure (h₁.smul_measure (by simp)) (h₂.smul_measure (by simp))]
  norm_num [integral_smul_measure, feature]

example : meanFieldRisk feature data midpoint = (1 / 2 : ℝ) := by
  norm_num [meanFieldRisk, data_integral, midpoint_network]

example : meanFieldRisk feature data midpoint <
    (1 / 2 : ℝ) * meanFieldRisk feature data (Measure.dirac 1) +
      (1 / 2 : ℝ) * meanFieldRisk feature data (Measure.dirac (-1)) := by
  have hmid : meanFieldRisk feature data midpoint = (1 / 2 : ℝ) := by
    norm_num [meanFieldRisk, data_integral, midpoint_network]
  rw [hmid]
  norm_num [meanFieldRisk, data_integral, meanFieldNetwork, feature]

end CSLibExtTest.ComputerScience.MeanFieldRepresentation
