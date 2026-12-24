/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.TransEthnicLDScore
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Regression tests for trans-ethnic LD-score regression -/

namespace DomainsTest.Biology.StatisticalGenetics.TransEthnicLDScore

open Domains.Biology.StatisticalGenetics.TransEthnicLDScore
open MathlibExt.Biology.StatisticalGenetics.StratifiedLDScore (Model)
open MeasureTheory ProbabilityTheory

private noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

private noncomputable def P : Measure Bool := bernoulliMeasure true false half

private instance : IsProbabilityMeasure P := by unfold P; infer_instance

private def signEffect (b : Bool) : ℝ := if b then 1 else -1

private theorem memLp_signEffect : MemLp signEffect 2 P := by
  refine MemLp.mono_exponent (memLp_top_of_bound ?_ 1 ?_) (by simp)
  · exact (measurable_of_finite signEffect).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun b => by cases b <;> norm_num [signEffect]

private theorem mean_signEffect : (∫ b, signEffect b ∂P) = 0 := by
  rw [P, integral_bernoulliMeasure]
  norm_num [half, signEffect, smul_eq_mul]

private theorem secondMoment_signEffect : (∫ b, signEffect b * signEffect b ∂P) = 1 := by
  rw [P, integral_bernoulliMeasure]
  norm_num [half, signEffect, smul_eq_mul]

private noncomputable def oneSnpModel (N : ℕ) : Model P N 1 where
  sigma2 := fun _ => 1
  sigmaE2 := 0
  beta := fun _ => signEffect
  eps := fun _ _ => 0
  memLp_beta := fun _ => memLp_signEffect
  memLp_eps := fun _ => memLp_const 0
  integral_beta_mul k l := by rw [Subsingleton.elim l k, ite_eq_left rfl]; exact secondMoment_signEffect
  integral_eps_mul := fun _ _ => by simp
  integral_beta_mul_eps := fun _ _ => by simp

private noncomputable def sameEffects :
    CrossPopulationModel P 4 9 1 (fun _ (_ : Fin 1) => 1) (fun _ => 1) where
  first := oneSnpModel 4
  second := oneSnpModel 9
  error₁ := fun _ _ => 0
  error₂ := fun _ _ => 0
  mean_beta₁ := fun _ => mean_signEffect
  mean_beta₂ := fun _ => mean_signEffect
  integrable_error₁ := fun _ => integrable_zero _ _ _
  integrable_error₂ := fun _ => integrable_zero _ _ _
  mean_error₁ := fun _ => by simp
  mean_error₂ := fun _ => by simp
  indep_errors := indepFun_const_left _ _
  indep_effects_errors := indepFun_const_right _ _
  covariance_beta k l := by
    rw [Subsingleton.elim l k, ite_eq_left rfl]
    change covariance signEffect signEffect P = _
    simp only [covariance, mean_signEffect, sub_zero, secondMoment_signEffect]
    simp

example :
    ∫ b, marginalZ 4 (fun _ _ => 1) (fun _ => 2) sameEffects.first.beta sameEffects.error₁ 0 b *
        marginalZ 9 (fun _ _ => 1) (fun _ => 3) sameEffects.second.beta sameEffects.error₂ 0 b ∂P =
      36 := by
  rw [integral_marginalZ_mul sameEffects]
  have h : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [crossLDScore, h]

-- One regression row, product 36, and cross-LD score 6 recover a covariance coefficient of 1.
example : IsWeightedFit 4 9 ({0} : Finset (Fin 1)) (fun _ => 1) (fun _ => 6) (fun _ => 6)
    (fun _ (_ : Fin 1) => 6) (fun _ => 1) := by
  rw [IsWeightedFit, isMinOn_iff]
  intro b _
  have h : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.sum_singleton, Fin.sum_univ_one, NNReal.coe_one, one_mul]
  norm_num [h]
  positivity

example : categoryTotal ({0} : Finset (Fin 1))
    (fun _ (c : Fin 2) => if c = 0 then 1 else 3) (fun c => if c = 0 then 2 else 4) = 14 := by
  norm_num [categoryTotal, Fin.sum_univ_two]

-- At marker zero, only marker one's annotation contributes. Its standard deviations are 2 and 3.
example : crossLDScore (M := 2) (fun _ _ => 1) (fun _ _ => 1)
    (fun k => if k = 0 then 1 else 2) (fun k => if k = 0 then 1 else 3)
    (fun k (_ : Fin 1) => if k = 0 then 0 else 2) 0 0 = 12 := by
  norm_num [crossLDScore, Fin.sum_univ_two]

end DomainsTest.Biology.StatisticalGenetics.TransEthnicLDScore
