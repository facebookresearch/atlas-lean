/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.KLLossGradient
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Gradients of the KL estimates used as losses: examples

On the two responses `true` and `false`, against the reference `(1/4, 3/4)`:

* the log-ratio estimate of the uniform distribution at `false` is `-log (3/2)`, and its squared
  log-ratio estimate at `true` is `(log 2)^2 / 2`;
* for the logistic family `π_θ = (σ(θ), 1 - σ(θ))`, with `σ(θ) = 1 / (1 + exp (-θ))`, every
  hypothesis of the two theorems holds at every parameter;
* at `θ = 0`, where `π_0` is uniform, the expected gradient of the third estimate is `1/4`, the
  gradient of `KL(π_ref ‖ π_θ)`, while the gradient of `KL(π_θ ‖ π_ref)`, which the expected
  gradient of the second estimate gives, is `(log 3) / 4`; the two differ.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.KLLossGradient

open MeasureTheory InformationTheory Cslib.MachineLearning.VerifiableRewards
open scoped ENNReal Gradient

/-- The uniform distribution on `Bool`. -/
noncomputable def unif : PMF Bool :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- The reference distribution `(1/4, 3/4)` on `(true, false)`. -/
noncomputable def ref : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 1 / 4 else 3 / 4)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

theorem unif_toReal (b : Bool) : (unif b).toReal = 1 / 2 := by
  rw [unif, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

theorem ref_toReal (b : Bool) : (ref b).toReal = if b then 1 / 4 else 3 / 4 := by
  rw [ref, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

theorem ref_ne_zero (b : Bool) : ref b ≠ 0 := by
  intro h
  have := ref_toReal b
  rw [h, ENNReal.toReal_zero] at this
  cases b <;> norm_num at this

example : logRatioEstimate unif ref false = -Real.log (3 / 2) := by
  rw [logRatioEstimate, ref_toReal, unif_toReal]
  norm_num

example : sqLogRatioEstimate unif ref true = Real.log 2 ^ 2 / 2 := by
  rw [sqLogRatioEstimate, ref_toReal, unif_toReal]
  norm_num
  rw [one_div, Real.log_inv, neg_sq]

/-! ### The logistic family -/

/-- The logistic function `σ(θ) = 1 / (1 + exp (-θ))`. -/
noncomputable def sigma (θ : ℝ) : ℝ := (1 + Real.exp (-θ))⁻¹

theorem sigma_pos (θ : ℝ) : 0 < sigma θ := by
  unfold sigma
  positivity

theorem sigma_lt_one (θ : ℝ) : sigma θ < 1 := by
  unfold sigma
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))

theorem sigma_zero : sigma 0 = 1 / 2 := by
  norm_num [sigma]

theorem hasDerivAt_sigma (θ : ℝ) :
    HasDerivAt sigma (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) θ := by
  have h : HasDerivAt (fun θ => 1 + Real.exp (-θ)) (-Real.exp (-θ)) θ := by
    simpa using ((Real.hasDerivAt_exp (-θ)).comp θ (hasDerivAt_neg θ)).const_add 1
  have hne : 1 + Real.exp (-θ) ≠ 0 := by positivity
  refine (h.inv hne).congr_deriv ?_
  ring

theorem hasDerivAt_sigma_zero : HasDerivAt sigma (1 / 4) 0 := by
  refine (hasDerivAt_sigma 0).congr_deriv ?_
  norm_num

/-- The logistic family `π_θ = (σ(θ), 1 - σ(θ))` on `(true, false)`. -/
noncomputable def fam (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then sigma θ else 1 - sigma θ)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add (sigma_pos θ).le (sub_nonneg.2 (sigma_lt_one θ).le)]
    simp)

theorem fam_toReal (θ : ℝ) (b : Bool) :
    (fam θ b).toReal = if b then sigma θ else 1 - sigma θ := by
  rw [fam, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact (sigma_pos θ).le
  · exact sub_nonneg.2 (sigma_lt_one θ).le

theorem fam_toReal_pos (θ : ℝ) (b : Bool) : 0 < (fam θ b).toReal := by
  rw [fam_toReal]
  split_ifs
  · exact sigma_pos θ
  · exact sub_pos.2 (sigma_lt_one θ)

theorem fam_pos (θ : ℝ) (b : Bool) : 0 < fam θ b :=
  (ENNReal.toReal_pos_iff.mp (fam_toReal_pos θ b)).1

theorem fam_differentiableAt (θ : ℝ) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (fam θ' b).toReal) θ := by
  simp_rw [fam_toReal]
  cases b
  · exact ((hasDerivAt_sigma θ).const_sub 1).differentiableAt
  · exact (hasDerivAt_sigma θ).differentiableAt

/-- Every hypothesis of the theorem on expected gradients holds for the logistic family. -/
example (θ : ℝ) :
    ∑ b, (fam θ b).toReal • ∇ (fun θ' => logRatioEstimate (fam θ') ref b) θ = 0 :=
  (sum_smul_gradient_klEstimates fam ref (fam_pos θ) (fam_differentiableAt θ) ref_ne_zero).1

/-- Every hypothesis of the theorem on the gradients of the means holds for the logistic family. -/
example (θ : ℝ) :
    ∇ (fun θ' => ∑ b, (fam θ' b).toReal * klEstimate (fam θ') ref b) θ =
      ∇ (fun θ' => (klDiv (fam θ').toMeasure ref.toMeasure).toReal) θ :=
  (gradient_sum_mul_klEstimates fam ref (fam_pos θ) (fam_differentiableAt θ) ref_ne_zero).2

/-! ### The two divergences have different gradients at `θ = 0` -/

-- `KL(π_ref ‖ π_θ) = (1/4) log ((1/4) / σ(θ)) + (3/4) log ((3/4) / (1 - σ(θ)))`.
theorem klDiv_ref_fam (θ : ℝ) :
    (klDiv ref.toMeasure (fam θ).toMeasure).toReal =
      1 / 4 * Real.log (1 / 4 / sigma θ) + 3 / 4 * Real.log (3 / 4 / (1 - sigma θ)) := by
  rw [toReal_klDiv_toMeasure fun b h => absurd h (fam_pos θ b).ne', Fintype.sum_bool,
    ref_toReal, ref_toReal, fam_toReal, fam_toReal]
  simp

-- `KL(π_θ ‖ π_ref) = σ(θ) log (σ(θ) / (1/4)) + (1 - σ(θ)) log ((1 - σ(θ)) / (3/4))`.
theorem klDiv_fam_ref (θ : ℝ) :
    (klDiv (fam θ).toMeasure ref.toMeasure).toReal =
      sigma θ * Real.log (sigma θ / (1 / 4)) +
        (1 - sigma θ) * Real.log ((1 - sigma θ) / (3 / 4)) := by
  rw [toReal_klDiv_toMeasure fun b h => absurd h (ref_ne_zero b), Fintype.sum_bool,
    ref_toReal, ref_toReal, fam_toReal, fam_toReal]
  simp

theorem gradient_klDiv_ref_fam_zero :
    ∇ (fun θ => (klDiv ref.toMeasure (fam θ).toMeasure).toReal) 0 = 1 / 4 := by
  simp_rw [klDiv_ref_fam]
  have h1 : HasDerivAt (fun θ => 1 / 4 * Real.log (1 / 4 / sigma θ))
      (1 / 4 * (-2 * (1 / 4))) 0 := by
    refine (((hasDerivAt_const (x := (0 : ℝ)) (c := (1 / 4 : ℝ))).div hasDerivAt_sigma_zero
      (sigma_pos 0).ne').log (div_pos (by norm_num) (sigma_pos 0)).ne' |>.const_mul (1 / 4)
      |>.congr_deriv ?_)
    simp only [Pi.div_apply, sigma_zero]
    norm_num
  have h2 : HasDerivAt (fun θ => 3 / 4 * Real.log (3 / 4 / (1 - sigma θ)))
      (3 / 4 * (2 * (1 / 4))) 0 := by
    refine (((hasDerivAt_const (x := (0 : ℝ)) (c := (3 / 4 : ℝ))).div
      (hasDerivAt_sigma_zero.const_sub 1) (sub_pos.2 (sigma_lt_one 0)).ne').log
      (div_pos (by norm_num) (sub_pos.2 (sigma_lt_one 0))).ne' |>.const_mul (3 / 4)
      |>.congr_deriv ?_)
    simp only [Pi.div_apply, sigma_zero]
    norm_num
  exact ((h1.add h2).hasGradientAt').gradient.trans (by norm_num)

theorem gradient_klDiv_fam_ref_zero :
    ∇ (fun θ => (klDiv (fam θ).toMeasure ref.toMeasure).toReal) 0 = Real.log 3 / 4 := by
  simp_rw [klDiv_fam_ref]
  have h1 : HasDerivAt (fun θ => sigma θ * Real.log (sigma θ / (1 / 4)))
      (1 / 4 * Real.log 2 + 1 / 4) 0 := by
    refine (hasDerivAt_sigma_zero.mul ((hasDerivAt_sigma_zero.div_const (1 / 4)).log
      (div_pos (sigma_pos 0) (by norm_num)).ne')).congr_deriv ?_
    rw [sigma_zero]
    norm_num
  have h2 : HasDerivAt (fun θ => (1 - sigma θ) * Real.log ((1 - sigma θ) / (3 / 4)))
      (-(1 / 4) * Real.log (2 / 3) - 1 / 4) 0 := by
    refine ((hasDerivAt_sigma_zero.const_sub 1).mul
      (((hasDerivAt_sigma_zero.const_sub 1).div_const (3 / 4)).log
        (div_pos (sub_pos.2 (sigma_lt_one 0)) (by norm_num)).ne')).congr_deriv ?_
    rw [sigma_zero]
    norm_num
    ring
  refine ((h1.add h2).hasGradientAt').gradient.trans ?_
  rw [Real.log_div (by norm_num) (by norm_num)]
  ring

/-- At `θ = 0`, the expected gradient of the third estimate used as a loss is `1/4`. -/
example :
    ∑ b, (fam 0 b).toReal • ∇ (fun θ' => klEstimate (fam θ') ref b) 0 = 1 / 4 := by
  rw [(sum_smul_gradient_klEstimates fam ref (fam_pos 0) (fam_differentiableAt 0)
    ref_ne_zero).2.2, gradient_klDiv_ref_fam_zero]

/-- At `θ = 0`, the expected gradient of the second estimate used as a loss is `(log 3) / 4`. -/
example :
    ∑ b, (fam 0 b).toReal • ∇ (fun θ' => sqLogRatioEstimate (fam θ') ref b) 0 =
      Real.log 3 / 4 := by
  rw [(sum_smul_gradient_klEstimates fam ref (fam_pos 0) (fam_differentiableAt 0)
    ref_ne_zero).2.1, gradient_klDiv_fam_ref_zero]

/-- The two gradients differ: `log 3 > 1`, since `3 > e`. -/
example : (1 / 4 : ℝ) ≠ Real.log 3 / 4 := by
  have h : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  intro h'
  linarith

end CSLibExtTest.MachineLearning.VerifiableRewards.KLLossGradient
