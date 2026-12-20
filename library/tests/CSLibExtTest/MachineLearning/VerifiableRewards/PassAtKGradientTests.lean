/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.PassAtKGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the pass@k policy gradient

* Counting: two of `(true, false, true)` are correct when only `true` is.
* The weights: with `n = 4`, `k = 2` and one correct response, a correct response gets `1/2` and an
  incorrect one `1/6`; with `n = k = 1` they are `1` and `0`, so the estimate is REINFORCE with a
  `0`–`1` reward.
* The binomial count: two fair draws have on average one correct response, and the pass@1
  estimate from them has mean `1/2`.
* The gradient of pass@1 is the gradient of the success probability.
* The unbiasedness statements, with and without a baseline, applied to a general family.
* A concrete family: the logistic family on `Bool`, with probabilities `σ(θ)` and `1 - σ(θ)` for
  `θ ∈ ℝ` and `true` the only correct response. At `θ = 0` the gradient of pass@2 is
  `2 (1 - σ(0)) σ'(0) = 1/4`, and the estimate from two draws has mean `1/4`, through the
  unbiasedness theorem and also by summing the four outcomes directly.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.PassAtKGradient

open Cslib.MachineLearning.VerifiableRewards Finset
open scoped Gradient

example : successCount ({true} : Finset Bool) ![true, false, true] = 2 := by decide

example : passAtKWeight 4 2 1 True = 1 / 2 := by
  norm_num [passAtKWeight]

example : passAtKWeight 4 2 1 False = 1 / 6 := by
  norm_num [passAtKWeight, passAtKEstimator, Nat.choose]

example (c : ℕ) : passAtKWeight 1 1 c True = 1 := by
  norm_num [passAtKWeight]

example (c : ℕ) : passAtKWeight 1 1 c False = 0 := by
  norm_num [passAtKWeight, passAtKEstimator]

/-- Equal weights on `Bool`. -/
noncomputable def half : Bool → ℝ := fun _ => 1 / 2

theorem sum_half : ∑ z, half z = 1 := by norm_num [half]

-- Two fair draws: one correct response on average.
example : ∑ y : Fin 2 → Bool, (∏ i, half (y i)) * (successCount {true} y : ℝ) = 1 := by
  rw [sum_prod_mul_successCount half sum_half {true} 2 (fun m => (m : ℝ))]
  norm_num [half, sum_range_succ, Fintype.sum_bool]

-- The pass@1 estimate from two fair draws has mean `1/2`.
example : ∑ y : Fin 2 → Bool, (∏ i, half (y i)) * passAtKEstimator 2 1 (successCount {true} y) =
    1 / 2 := by
  rw [sum_prod_mul_passAtKEstimator half (fun _ => by norm_num [half]) sum_half {true}
    (by norm_num)]
  norm_num [passAtK, half, Fintype.sum_bool]

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype Y] [DecidableEq Y]

-- The gradient of pass@1 is the gradient of the success probability.
example (p : E → PMF Y) (C : Finset Y) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∇ (fun θ' => passAtK 1 (successProb p C θ')) θ = ∇ (successProb p C) θ := by
  rw [(gradient_passAtK_successProb p C 1 hpos hdiff).1]
  simp

-- Unbiasedness from `n = 3` responses for pass@2.
example (p : E → PMF Y) (C : Finset Y) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∑ y : Fin 3 → Y, (∏ i, (p θ (y i)).toReal) • passAtKGradientEstimate p C 2 y θ =
      ((2 : ℝ) * (1 - successProb p C θ)) • ∇ (successProb p C) θ := by
  rw [sum_prod_smul_passAtKGradientEstimate p C (by norm_num) (by norm_num) hpos hdiff,
    (gradient_passAtK_successProb p C 2 hpos hdiff).1]
  norm_num

-- A baseline from the other responses: the pass@2 estimate from them, for `n = 4` responses.
example (p : E → PMF Y) (C : Finset Y) {θ : E} (hpos : ∀ y, 0 < p θ y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∑ y : Fin 4 → Y, (∏ i, (p θ (y i)).toReal) •
        ∑ i, (passAtKWeight 4 2 (successCount C y) (y i ∈ C) -
            passAtKEstimator 3 2 (successCount C (Fin.removeNth i y))) •
          ∇ (fun θ' => Real.log (p θ' (y i)).toReal) θ =
      ∇ (fun θ' => passAtK 2 (successProb p C θ')) θ :=
  sum_prod_smul_passAtKGradientEstimate_sub_baseline p C (N := 3) (by norm_num) (by norm_num)
    (fun _ y' => passAtKEstimator 3 2 (successCount C y')) hpos hdiff

/-! ### The logistic family on `Bool` -/

/-- The logistic family: `true` with probability `σ(θ)`, `false` with probability `1 - σ(θ)`. -/
noncomputable def bern (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then Real.sigmoid θ else 1 - Real.sigmoid θ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (Real.sigmoid_nonneg θ) (by linarith [Real.sigmoid_lt_one θ])]
    simp)

theorem bern_toReal (θ : ℝ) (b : Bool) :
    (bern θ b).toReal = if b then Real.sigmoid θ else 1 - Real.sigmoid θ := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact Real.sigmoid_nonneg θ
  · linarith [Real.sigmoid_lt_one θ]

theorem bern_pos (θ : ℝ) (b : Bool) : 0 < bern θ b := by
  rw [bern, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  split_ifs
  · exact Real.sigmoid_pos θ
  · linarith [Real.sigmoid_lt_one θ]

theorem bern_differentiableAt (θ : ℝ) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (bern θ' b).toReal) θ := by
  simp_rw [bern_toReal]
  cases b
  · exact (differentiableAt_const 1).sub (Real.hasDerivAt_sigmoid θ).differentiableAt
  · exact (Real.hasDerivAt_sigmoid θ).differentiableAt

theorem successProb_bern : successProb bern {true} = Real.sigmoid := by
  funext θ
  simp [successProb, bern_toReal]

-- At `θ = 0`, the gradient of pass@2 is `2 (1 - 1/2) · 1/4 = 1/4`.
theorem gradient_passAtK_bern :
    ∇ (fun θ' => passAtK 2 (successProb bern {true} θ')) 0 = 1 / 4 := by
  rw [(gradient_passAtK_successProb bern {true} 2 (bern_pos 0) (bern_differentiableAt 0)).1,
    successProb_bern, (Real.hasDerivAt_sigmoid 0).hasGradientAt'.gradient, Real.sigmoid_zero]
  norm_num

-- The estimate of the gradient of pass@2 from two draws has mean `1/4`.
example : ∑ y : Fin 2 → Bool, (∏ i, (bern 0 (y i)).toReal) •
    passAtKGradientEstimate bern {true} 2 y 0 = 1 / 4 := by
  rw [sum_prod_smul_passAtKGradientEstimate bern {true} (by norm_num) le_rfl (bern_pos 0)
    (bern_differentiableAt 0), gradient_passAtK_bern]

-- The same mean from the four outcomes: only `(true, true)` contributes, with weights `1` and
-- scores `(log σ)'(0) = 1/2`, so the mean is `1/4 · (1/2 + 1/2)`.
example : ∑ y : Fin 2 → Bool, (∏ i, (bern 0 (y i)).toReal) •
    passAtKGradientEstimate bern {true} 2 y 0 = 1 / 4 := by
  have h1 : ∇ (fun θ' => Real.log (Real.sigmoid θ')) 0 = 1 / 2 := by
    rw [((Real.hasDerivAt_sigmoid 0).log (Real.sigmoid_pos 0).ne').hasGradientAt'.gradient,
      Real.sigmoid_zero]
    norm_num
  have h0 : ∇ (fun θ' => Real.log (1 - Real.sigmoid θ')) 0 = -(1 / 2) := by
    have hd : HasDerivAt (fun θ' : ℝ => 1 - Real.sigmoid θ')
        (-(Real.sigmoid 0 * (1 - Real.sigmoid 0))) 0 := by
      simpa using (Real.hasDerivAt_sigmoid 0).const_sub 1
    rw [(hd.log (by rw [Real.sigmoid_zero]; norm_num)).hasGradientAt'.gradient, Real.sigmoid_zero]
    norm_num
  have hc : ∀ a b : Bool, successCount ({true} : Finset Bool)
      (Fin.cons a (Fin.cons b finZeroElim) : Fin 2 → Bool) =
        (if a then 1 else 0) + (if b then 1 else 0) := by
    intro a b
    cases a <;> cases b <;> decide
  rw [← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [piFinTwoEquiv, passAtKGradientEstimate, passAtKWeight, passAtKEstimator, hc, bern_toReal,
    h0, h1, Real.sigmoid_zero, Fin.sum_univ_two]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.PassAtKGradient
