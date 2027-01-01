/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LeaveOneOutPolicyGradient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the policy-gradient estimate that corrects a critic with one return

Two actions with the behaviour law `μ = (1/4, 3/4)`. The return of the first action is `0` or `2`
with probability `1/2` each (`Q^π = 1`, `v = 1`), the return of the second is `1` (`Q^π = 1`,
`v = 0`), the critic is `0` (errors `e = (-1, -1)`), and `g = (1, 2)` in `ℝ`.

* With `β = 1` the bias is `-5/4` and the variance is `7/16`.
* With `β = 1/μ` there is no bias.
* With the truncated coefficients `min(2, 1/μ)` the bias is `-1/2`, equal to its bound.
* The coefficients `e² / (e² + v)` are `(1/2, 1)`. For the orthogonal vectors `g = (e₁, e₂)` of `ℝ²`
  they have the mean squared error `9/8`, the least one; `β = 1` has the mean squared error `5/4`.

Two actions with the uniform behaviour law, returns `0` or `2` with probability `1/2` each, the
critic `2` for both actions, and `g = (-1, 1)`, which sums to `0` like the gradients of the
probabilities of a policy: the coefficients `e² / (e² + v) = 1/2` have the mean squared error
`1/2`, and the coefficients `0` have the mean squared error `0`. So orthogonality is needed.
-/

namespace Cslib.MachineLearning.LeaveOneOutPolicyGradient

-- The behaviour law.
private noncomputable def μ₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]

-- The law of the noise given the action.
private noncomputable def w₀ : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]

-- The returns.
private noncomputable def R₀ : Fin 2 → Fin 2 → ℝ := ![![0, 2], ![1, 1]]

-- The critic.
private def Q₀ : Fin 2 → ℝ := ![0, 0]

-- The gradients.
private def g₀ : Fin 2 → ℝ := ![1, 2]

-- The weights sum to `1`.
private theorem hμ₀ : ∑ a, μ₀ a = 1 := by simp [μ₀, Fin.sum_univ_two]; norm_num

-- The noise weights sum to `1`.
private theorem hw₀ : ∀ a, ∑ ω, w₀ a ω = 1 := fun _ ↦ by simp [w₀, Fin.sum_univ_two]; norm_num

-- The action values are `(1, 1)` and the variances `(1, 0)`.
private theorem trueQ₀ : ∀ a, trueQ w₀ R₀ a = 1 := fun a ↦ by
  fin_cases a <;> simp [trueQ, w₀, R₀, Fin.sum_univ_two]; norm_num

-- The variances of the returns.
private theorem returnVar₀ : returnVar w₀ R₀ 0 = 1 ∧ returnVar w₀ R₀ 1 = 0 := by
  simp only [returnVar, trueQ₀]
  simp [w₀, R₀, Fin.sum_univ_two]
  norm_num

/-! ### Bias and variance with `β = 1` -/

-- The bias with `β = 1` is `-5/4`.
example : meanEst μ₀ w₀ (fun _ ↦ 1) Q₀ g₀ R₀ - pgTarget w₀ R₀ g₀ = -5 / 4 := by
  rw [(leaveOneOut_bias_variance μ₀ w₀ R₀ Q₀ g₀ hμ₀ hw₀).1]
  simp [trueQ₀, μ₀, Q₀, g₀, Fin.sum_univ_two]
  norm_num

-- The variance with `β = 1` is `7/16`.
example : varEst μ₀ w₀ (fun _ ↦ 1) Q₀ g₀ R₀ = 7 / 16 := by
  rw [(leaveOneOut_bias_variance μ₀ w₀ R₀ Q₀ g₀ hμ₀ hw₀).2.1]
  simp [trueQ₀, returnVar₀, μ₀, Q₀, g₀, Fin.sum_univ_two]
  norm_num

/-! ### No bias with `β = 1/μ` -/

-- With `β = 1/μ` the estimate is unbiased.
example : meanEst μ₀ w₀ (fun a ↦ (μ₀ a)⁻¹) Q₀ g₀ R₀ = pgTarget w₀ R₀ g₀ := by
  rw [← sub_eq_zero, (leaveOneOut_bias_variance μ₀ w₀ R₀ Q₀ g₀ hμ₀ hw₀).1]
  simp [μ₀, Fin.sum_univ_two]

/-! ### Truncated coefficients -/

-- With `min(2, 1/μ)` the bias is `-1/2`, and its norm equals the bound.
example : meanEst μ₀ w₀ (fun a ↦ min 2 (μ₀ a)⁻¹) Q₀ g₀ R₀ - pgTarget w₀ R₀ g₀ = -1 / 2 ∧
    ∑ a ∈ Finset.univ.filter (fun a ↦ 2 * μ₀ a < 1),
      (1 - 2 * μ₀ a) * |Q₀ a - trueQ w₀ R₀ a| * ‖g₀ a‖ = 1 / 2 := by
  constructor
  · rw [(leaveOneOut_bias_variance μ₀ w₀ R₀ Q₀ g₀ hμ₀ hw₀).1]
    simp [trueQ₀, μ₀, Q₀, g₀, Fin.sum_univ_two]
    norm_num
  · rw [Finset.sum_filter]
    simp [trueQ₀, μ₀, Q₀, g₀, Fin.sum_univ_two]
    norm_num

/-! ### The best coefficients -/

-- The best coefficients are `e² / (e² + v) = (1/2, 1)`.
example : (Q₀ 0 - trueQ w₀ R₀ 0) ^ 2 / ((Q₀ 0 - trueQ w₀ R₀ 0) ^ 2 + returnVar w₀ R₀ 0) = 1 / 2 ∧
    (Q₀ 1 - trueQ w₀ R₀ 1) ^ 2 / ((Q₀ 1 - trueQ w₀ R₀ 1) ^ 2 + returnVar w₀ R₀ 1) = 1 := by
  simp [trueQ₀, returnVar₀, Q₀]
  norm_num

-- For the unit vectors of `ℝ²` these coefficients are the best ones, with the mean squared error
-- `7/8 + 1/4 = 9/8`; the coefficients `1` have the mean squared error `1 + 1/4 = 5/4`.
example : let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun a ↦ EuclideanSpace.single a 1
    mseEst μ₀ w₀ ![1 / 2, 1] Q₀ g R₀ = 9 / 8 ∧ mseEst μ₀ w₀ (fun _ ↦ 1) Q₀ g R₀ = 5 / 4 ∧
      ∀ β : Fin 2 → ℝ, 9 / 8 ≤ mseEst μ₀ w₀ β Q₀ g R₀ := by
  intro g
  have horth : Pairwise fun a b ↦ inner ℝ (g a) (g b) = 0 := fun a b hab ↦ by
    simp [g, EuclideanSpace.inner_single_left, hab]
  have hμ : ∀ a, 0 ≤ μ₀ a := fun a ↦ by fin_cases a <;> norm_num [μ₀]
  have hw : ∀ a ω, 0 ≤ w₀ a ω := fun a ω ↦ by fin_cases ω <;> simp [w₀]
  obtain ⟨h1, -, h3⟩ := leaveOneOut_best_coefficient μ₀ w₀ R₀ Q₀ g hμ₀ hw₀ hμ hw horth
  have hn : ∀ a, ‖g a‖ ^ 2 = 1 := fun a ↦ by simp [g]
  have hbest : mseEst μ₀ w₀ ![1 / 2, 1] Q₀ g R₀ = 9 / 8 := by
    rw [h1]
    simp [trueQ₀, returnVar₀, μ₀, Q₀, hn, Fin.sum_univ_two]
    norm_num
  refine ⟨hbest, ?_, fun β ↦ ?_⟩
  · rw [h1]
    simp [trueQ₀, returnVar₀, μ₀, Q₀, hn, Fin.sum_univ_two]
    norm_num
  · refine hbest.symm.le.trans ((congrArg (fun b ↦ mseEst μ₀ w₀ b Q₀ g R₀) ?_).le.trans (h3 β))
    funext a
    fin_cases a <;> simp [trueQ₀, returnVar₀, Q₀]
    norm_num

/-! ### Vectors that sum to zero -/

-- Both actions have the returns `0` or `2`, the critic is `2`, and `g = (-1, 1)`: the coefficients
-- `e² / (e² + v)` are `1/2`, with the mean squared error `1/2`, and the coefficients `0` have the
-- mean squared error `0`.
example : let μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let R : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![0, 2]
    let Q : Fin 2 → ℝ := fun _ ↦ 2
    let g : Fin 2 → ℝ := ![-1, 1]
    (∀ a, (Q a - trueQ w₀ R a) ^ 2 / ((Q a - trueQ w₀ R a) ^ 2 + returnVar w₀ R a) = 1 / 2) ∧
    mseEst μ w₀ (fun _ ↦ 1 / 2) Q g R = 1 / 2 ∧ mseEst μ w₀ (fun _ ↦ 0) Q g R = 0 := by
  intro μ R Q g
  have hQ : ∀ a, trueQ w₀ R a = 1 := fun a ↦ by simp [trueQ, w₀, R, Fin.sum_univ_two]
  have hv : ∀ a, returnVar w₀ R a = 1 := fun a ↦ by
    simp only [returnVar, hQ]
    simp [w₀, R, Fin.sum_univ_two]
    norm_num
  have hG : pgTarget w₀ R g = 0 := by simp [pgTarget, hQ, g, Fin.sum_univ_two]
  refine ⟨fun a ↦ by rw [hQ, hv]; norm_num [Q], ?_, ?_⟩
  · simp only [mseEst, hG, estimate, Fin.sum_univ_two]
    simp [μ, w₀, R, Q, g]
    norm_num
  · simp only [mseEst, hG, estimate, Fin.sum_univ_two]
    simp [Q, g]

end Cslib.MachineLearning.LeaveOneOutPolicyGradient
