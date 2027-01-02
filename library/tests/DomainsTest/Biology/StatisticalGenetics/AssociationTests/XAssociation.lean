/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.StatisticalGenetics.AssociationTests.XAssociation
import Mathlib.Tactic.Ring

open Matrix MeasureTheory
open MathlibExt.Probability.Statistics.GLM (glmPredictor)
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open MathlibExt.Probability.Statistics.VectorInference (score)
open MathlibExt.Biology.StatisticalGenetics.XAssociation
open WantedExt.Biology.GLMReparametrizationWanted

noncomputable section

variable (Xf Xm : Matrix (Fin 1) (Fin 1) ℝ) (bf bm : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))

-- With one observation per sex the interaction model must reproduce both predictors.
example :
    glmPredictor (jointDesign true Xf Xm) 0 (jointCoefficients true bf bm).ofLp =
      Fin.append (glmPredictor (stratumDesign Xf) 0 bf.ofLp)
        (glmPredictor (stratumDesign Xm) 0 bm.ofLp) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [glmPredictor, add_zero, mulVec, dotProduct, jointDesign, of_apply,
      Fin.append_left, Fin.append_right, Fintype.sum_sum_type, Fin.sum_univ_add] <;>
    simp [jointCoefficients, stratumDesign, Fin.sum_univ_two, Fin.append, Fin.addCases,
      Fin.subNat]
  ring

-- With no female observations, the first row belongs to the male block.
example (X : Matrix (Fin 0) (Fin 1) ℝ) :
    jointDesign false X Xm (Fin.natAdd 0 0) (Sum.inr (Fin.natAdd 1 0)) = Xm 0 0 := by
  simp only [jointDesign, of_apply, Fin.append_right, Sum.elim_inr]

example (r : ℝ) (hr : r ≠ 0) :
    r * recodeCoefficients (fun _ => r) bf (Sum.inr 0) = bf (Sum.inr 0) := by
  simp [recodeCoefficients, mul_div_cancel₀ _ hr]

example : recodeCoefficients 0 bf (Sum.inl 0) = bf (Sum.inl 0) ∧
    recodeCoefficients 0 bf (Sum.inr 0) = 0 := by
  simp [recodeCoefficients]

-- A point-mass model at the sole admissible predictor; full and null coincide for p = 0.
example : IsLinkedModel id (Measure.dirac (0 : Fin 1 → ℝ)) (fun _ _ => 1) {0} := by
  refine ⟨inferInstance, ?_⟩
  rintro η (rfl : η = 0)
  simp [lawOf]
  exact ⟨inferInstance, integrable_dirac (by simp)⟩

example (X : Matrix (Fin 1) (Fin 0) ℝ) :
    IsFitPair (fun _ _ => 1) {0} (stratumDesign X) 0 0 0 := by
  simp [IsFitPair, designDomain, glmPredictor, designDensity, primaryNull, IsMaxOn, IsMaxFilter]

example (X : Matrix (Fin 1) (Fin 0) ℝ) :
    testTriple (Measure.dirac 0) (fun _ _ => 1) (stratumDesign X) 0 0 0 = (0, 0, 0) := by
  simp [testTriple, scoreStat, waldStat, likelihoodRatioStat, designDensity, score]

-- A constant density has zero information even when a maximum exists.
example (X : Matrix (Fin 1) (Fin 0) ℝ) :
    ¬ IsRegularFit (Measure.dirac 0) (fun _ _ => 1) (stratumDesign X) 0 0 := by
  intro h
  have hdet := h.2.2.2.2
  have hzero : informationMatrix (Measure.dirac 0) (fun _ _ => 1) (stratumDesign X) 0 = 0 := by
    ext
    simp [informationMatrix, MathlibExt.Probability.Statistics.VectorInference.fisherInformation,
      score, designDensity]
  simp [hzero] at hdet

example (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ) (y : Fin 1 → ℝ) :
    scoreTailSet f Xf 0 0 y = Set.univ := by
  ext
  simp [scoreTailSet]
