/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ContrastiveLearning.LatentClasses
import Mathlib.MeasureTheory.Measure.Real

/-! # Tests for latent classes for contrastive sampling -/

open MeasureTheory ProbabilityTheory Cslib.MachineLearning.ContrastiveLearning

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]

-- The triple law is a probability law.
example (M : LatentClassModel C X) : IsProbabilityMeasure M.tripleLaw := by
  unfold LatentClassModel.tripleLaw
  infer_instance

-- The collision probability lies in `[0, 1]`.
example (M : LatentClassModel C X) :
    0 ≤ M.collisionProbability ∧ M.collisionProbability ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

-- When `τ < 1`, conditioning on `c⁺ ≠ c⁻` gives a probability law on tasks.
example (M : LatentClassModel C X) (h : M.collisionProbability < 1) :
    IsProbabilityMeasure M.binaryTaskLaw := by
  unfold LatentClassModel.binaryTaskLaw
  refine cond_isProbabilityMeasure fun h0 => ?_
  have hc : {p : C × C | p.1 ≠ p.2} = {p : C × C | p.1 = p.2}ᶜ := rfl
  rw [hc, prob_compl_eq_zero_iff M.measurableSet_diagonal] at h0
  rw [LatentClassModel.collisionProbability, measureReal_def, h0] at h
  simp at h

-- The labelled-input law of a task does not depend on the order of its two classes.
example (M : LatentClassModel C X) (c₁ c₂ : C) :
    M.binaryTaskSampleLaw c₁ c₂ = M.binaryTaskSampleLaw c₂ c₁ := by
  rw [LatentClassModel.binaryTaskSampleLaw, LatentClassModel.binaryTaskSampleLaw, add_comm]

-- The labelled-input law of a task is a probability law.
example (M : LatentClassModel C X) (c₁ c₂ : C) :
    M.binaryTaskSampleLaw c₁ c₂ Set.univ = 1 := by
  simp only [LatentClassModel.binaryTaskSampleLaw, add_apply, smul_apply,
    ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one, smul_eq_mul]
  rw [ENNReal.inv_two_add_inv_two]

/-- A model with a single class `true`, whose inputs are drawn from the point mass at `true`. -/
private noncomputable def pointModel : LatentClassModel Bool Bool where
  classLaw := Measure.dirac true
  isProbabilityMeasure_classLaw := inferInstance
  inputLaw := Kernel.const Bool (Measure.dirac true)
  isMarkovKernel_inputLaw := inferInstance
  measurableSet_diagonal := (Set.toFinite _).measurableSet

-- With a single class, two drawn classes always collide: `τ = 1`.
example : pointModel.collisionProbability = 1 := by
  rw [LatentClassModel.collisionProbability, measureReal_def]
  simp [pointModel, Measure.dirac_prod_dirac]
