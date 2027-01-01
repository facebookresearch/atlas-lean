/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BestOfKGradient
import CSLibExt.MachineLearning.VerifiableRewards.PassAtKGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the policy gradient of the best of k answers

Every hypothesis of the theorems is proved for these examples.

* A sure answer of reward 1/2 against a lottery of rewards 0 and 9/10 with probability 1/2 each:
  the mean prefers the sure answer (1/2 against 9/20) and the best of 2 the lottery (27/40
  against 1/2). The margins of the lottery have total mean $2 (27/40 - 9/20) = 9/20$, and its
  reward $R_2$ is 0 at the value 0.
* Rewards 0 and 1, against the pass@k gradient: for the logistic family on `Bool`, with
  probabilities $\sigma(\theta)$ and $1 - \sigma(\theta)$ and `true` the only correct answer, the
  expected best of 2 is pass@2, and at $\theta = 0$ the reward form of the gradient gives the value
  $1/4$ of the pass@2 gradient. For 2 draws, each margin is the weight of the pass@2 estimate
  from $n = 2$ draws less the pass@1 estimate from the other draw.
-/

namespace CSLibExtTest.MachineLearning.BestOfKGradient

open Cslib.MachineLearning.BestOfKGradient Cslib.MachineLearning.VerifiableRewards Finset
open scoped Gradient

-- A sum over 1 draw.
private theorem sum_one {Y : Type*} [Fintype Y] (F : (Fin 1 → Y) → ℝ) :
    ∑ y, F y = ∑ a, F (fun _ => a) := by
  rw [← (Equiv.funUnique (Fin 1) Y).symm.sum_comp]
  rfl

-- A sum over 2 draws.
private theorem sum_two {Y : Type*} [Fintype Y] (F : (Fin 2 → Y) → ℝ) :
    ∑ y, F y = ∑ a, ∑ b, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Y).symm.sum_comp, Fintype.sum_prod_type]
  rfl

-- The largest of 2 rewards.
private theorem iSup_two (f : Fin 2 → ℝ) : ⨆ m, f m = max (f 0) (f 1) := by
  have hb := (Set.finite_range f).bddAbove
  exact le_antisymm (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩))
    (max_le (le_ciSup hb 0) (le_ciSup hb 1))

-- The largest reward of the draws other than `i`, for 2 draws.
private theorem iSup_ne (f : Fin 2 → ℝ) (m : Fin 2) :
    ⨆ j : {j : Fin 2 // j ≠ m}, f j = f (1 - m) := by
  have : Nonempty {j : Fin 2 // j ≠ m} := ⟨⟨1 - m, by fin_cases m <;> decide⟩⟩
  refine le_antisymm (ciSup_le fun ⟨j, hj⟩ => ?_)
    (le_ciSup (Set.finite_range fun j : {j : Fin 2 // j ≠ m} => f j).bddAbove
      ⟨1 - m, by fin_cases m <;> decide⟩)
  fin_cases m <;> fin_cases j <;> first | exact absurd rfl hj | simp

/-! ### A sure answer against a lottery -/

-- The lottery: rewards 9/10 and 0, with probability 1/2 each.
private noncomputable def lot : Bool → ℝ := fun b => if b then 9 / 10 else 0

example : bestOfK (fun _ : Bool => 1 / 2) lot 1 = 9 / 20 := by
  rw [bestOfK, sum_one]
  norm_num [drawMax, lot, Fintype.sum_bool]

example : bestOfK (fun _ : Bool => 1 / 2) lot 2 = 27 / 40 := by
  rw [bestOfK, sum_two]
  norm_num [drawMax, iSup_two, lot, Fintype.sum_bool]

example (k : ℕ) (hk : 1 ≤ k) : bestOfK (fun _ : Unit => 1) (fun _ => (1 / 2 : ℝ)) k = 1 / 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  simp [bestOfK, drawMax]

-- The margins of the lottery have total mean `2 (27/40 - 9/20) = 9/20`.
example : ∑ y : Fin 2 → Bool, (∏ _m : Fin 2, (1 / 2 : ℝ)) *
    ∑ m, max (lot (y m) - ⨆ j : {j : Fin 2 // j ≠ m}, lot (y j)) 0 = 9 / 20 := by
  refine (bestOfK_weights_mass (fun _ : Bool => (1 / 2 : ℝ)) lot
    (by norm_num [Fintype.sum_bool]) le_rfl).trans ?_
  rw [bestOfK, bestOfK, sum_one, sum_two]
  norm_num [drawMax, iSup_two, lot, Fintype.sum_bool]

-- The reward `R_2` of the lottery is 0 at the value 0.
example : bestOfKReward (fun _ : Bool => 1 / 2) lot 2 0 = 0 :=
  (bestOfKReward_shape _ lot (fun _ => by norm_num) 2).2.2 le_rfl 0 fun b => by
    cases b <;> norm_num [lot]

/-! ### Rewards 0 and 1, against the pass@k gradient -/

-- The logistic family: `true` with probability `σ(θ)`, `false` with probability `1 - σ(θ)`.
private noncomputable def bern (θ : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then Real.sigmoid θ else 1 - Real.sigmoid θ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (Real.sigmoid_nonneg θ) (by linarith [Real.sigmoid_lt_one θ])]
    simp)

-- Its probabilities.
private theorem bern_toReal (θ : ℝ) (b : Bool) :
    (bern θ b).toReal = if b then Real.sigmoid θ else 1 - Real.sigmoid θ := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact Real.sigmoid_nonneg θ
  · linarith [Real.sigmoid_lt_one θ]

-- They are positive.
private theorem bern_pos (θ : ℝ) (b : Bool) : 0 < bern θ b := by
  rw [bern, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  split_ifs
  · exact Real.sigmoid_pos θ
  · linarith [Real.sigmoid_lt_one θ]

-- They are differentiable.
private theorem bern_differentiableAt (θ : ℝ) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (bern θ' b).toReal) θ := by
  simp_rw [bern_toReal]
  cases b
  · exact (differentiableAt_const 1).sub (Real.hasDerivAt_sigmoid θ).differentiableAt
  · exact (Real.hasDerivAt_sigmoid θ).differentiableAt

-- The reward 1 for the correct answer `true`, 0 otherwise.
private def ind : Bool → ℝ := fun b => if b then 1 else 0

-- The expected best of 2 rewards 0 and 1 is pass@2.
example (θ : ℝ) : bestOfK (fun z => (bern θ z).toReal) ind 2 =
    passAtK 2 (successProb bern {true} θ) := by
  rw [bestOfK, sum_two]
  simp [drawMax, iSup_two, ind, bern_toReal, successProb, passAtK]
  ring

-- At `θ = 0` the reward form of the gradient of the best of 2 gives `1/4`, the pass@2 gradient.
example : ∇ (fun θ' => bestOfK (fun z => (bern θ' z).toReal) ind 2) 0 = 1 / 4 ∧
    ∇ (fun θ' => passAtK 2 (successProb bern {true} θ')) 0 = 1 / 4 := by
  have h1 : ∇ (fun θ' => Real.log (Real.sigmoid θ')) 0 = 1 / 2 := by
    rw [((Real.hasDerivAt_sigmoid 0).log (Real.sigmoid_pos 0).ne').hasGradientAt'.gradient,
      Real.sigmoid_zero]
    norm_num
  have hs : successProb bern {true} = Real.sigmoid := by
    funext θ
    simp [successProb, bern_toReal]
  constructor
  · rw [(gradient_bestOfK bern ind le_rfl (bern_pos 0) (bern_differentiableAt 0)).2]
    simp [bestOfKReward, sum_one, drawMax, ind, bern_toReal, h1, Real.sigmoid_zero]
    norm_num
  · rw [(gradient_passAtK_successProb bern {true} 2 (bern_pos 0) (bern_differentiableAt 0)).1,
      hs, (Real.hasDerivAt_sigmoid 0).hasGradientAt'.gradient, Real.sigmoid_zero]
    norm_num

-- For 2 draws, each margin is the weight of the pass@2 estimate from 2 draws less the pass@1
-- estimate from the other draw.
example (y : Fin 2 → Bool) (m : Fin 2) :
    max (ind (y m) - ⨆ j : {j : Fin 2 // j ≠ m}, ind (y j)) 0 =
      passAtKWeight 2 2 (successCount {true} y) (y m ∈ ({true} : Finset Bool)) -
        passAtKEstimator 1 1 (successCount {true} (Fin.removeNth m y)) := by
  have hc : ∀ a b : Bool, successCount ({true} : Finset Bool) ![a, b] =
      (if a then 1 else 0) + (if b then 1 else 0) := by decide
  have hr : ∀ (a b : Bool) (m : Fin 2), successCount ({true} : Finset Bool)
      (Fin.removeNth m ![a, b]) = if ![a, b] (1 - m) then 1 else 0 := by decide
  rw [iSup_ne (fun j => ind (y j))]
  obtain ⟨a, b, rfl⟩ : ∃ a b, y = ![a, b] := ⟨y 0, y 1, by ext j; fin_cases j <;> rfl⟩
  rw [hc, hr]
  fin_cases m <;> cases a <;> cases b <;> norm_num [ind, passAtKWeight, passAtKEstimator]

end CSLibExtTest.MachineLearning.BestOfKGradient
