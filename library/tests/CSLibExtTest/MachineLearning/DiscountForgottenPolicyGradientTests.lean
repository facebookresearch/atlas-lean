/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DiscountForgottenPolicyGradient
import CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for dropping the discount factor from the policy gradient

* A process with two states and two actions, uniform transitions and the reward `c` for the action
  `1`; the policy is the softmax of one logit per state, a parameter in the Euclidean plane, at the
  logits `0`, so that the gradients of the probabilities of different states are orthogonal.
  Every hypothesis of the first theorem is proved, with the unit state weights and the discount
  `1/2`.
  * `strict_ascent`: for `c = 1`, the derivative of the discounted value along the update is
    positive.
  * `stationary`: for `c = 0`, the update is `0`, and so is the derivative of the discounted value.
* `shared_half`: with the discount `1/2`, the update of the example of the second theorem is `1`,
  the derivatives of the values for the discounts `1/2` and `1` are `-1`, and the projected steps of
  size `1/4` from `1/2` reach the worst probability `1` after two steps.
-/

open Finset Cslib.MachineLearning.DiscountForgottenPolicyGradient
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex

namespace CSLibExtTest.MachineLearning.DiscountForgottenPolicyGradient

/-! ### Separate parameters -/

-- Two states and two actions, uniform transitions, the reward `c` for the action `1`.
noncomputable def twoStates (c : ℝ) : MDP (Fin 2) (Fin 2) ℝ where
  reward _ a := if a = 1 then c else 0
  prob _ _ _ := 1 / 2

theorem twoStates_stochastic (c : ℝ) : (twoStates c).Stochastic := by
  refine ⟨fun _ _ _ => by norm_num [twoStates], fun _ _ => ?_⟩
  norm_num [twoStates]

-- The softmax policy with the logit `t s` for the action `1` in state `s` and `0` for the action
-- `0`.
noncomputable def logitPolicy (t : EuclideanSpace ℝ (Fin 2)) : StochasticPolicy (Fin 2) (Fin 2) :=
  StochasticPolicy.softmax fun s a => if a = 1 then t s else 0

-- The gradients of the probabilities at the logits `0`.
noncomputable def logitGradient (s a : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  (if a = 1 then 1 / 4 else -1 / 4 : ℝ) • EuclideanSpace.single s 1

-- The sigmoid and its derivative at `0`.
theorem hasDerivAt_sigmoid :
    HasDerivAt (fun u : ℝ => Real.exp u / (1 + Real.exp u)) (1 / 4) 0 := by
  have h := (Real.hasDerivAt_exp 0).div ((Real.hasDerivAt_exp 0).const_add 1)
    (by positivity : (1 : ℝ) + Real.exp 0 ≠ 0)
  convert h using 1
  simp only [Real.exp_zero]
  norm_num

theorem hasDerivAt_sigmoid_zero :
    HasDerivAt (fun u : ℝ => 1 / (1 + Real.exp u)) (-1 / 4) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div ((Real.hasDerivAt_exp 0).const_add 1)
    (by positivity : (1 : ℝ) + Real.exp 0 ≠ 0)
  convert h using 1
  simp only [Real.exp_zero]
  norm_num

theorem logitPolicy_prob (t : EuclideanSpace ℝ (Fin 2)) (s a : Fin 2) :
    (logitPolicy t).prob s a =
      if a = 1 then Real.exp (t s) / (1 + Real.exp (t s)) else 1 / (1 + Real.exp (t s)) := by
  rw [logitPolicy, StochasticPolicy.softmax_prob, Fin.sum_univ_two]
  fin_cases a <;> simp

theorem hasFDerivAt_logitPolicy (s a : Fin 2) :
    HasFDerivAt (fun t => (logitPolicy t).prob s a) (innerSL ℝ (logitGradient s a)) 0 := by
  have hproj : HasFDerivAt (𝕜 := ℝ) (fun t : EuclideanSpace ℝ (Fin 2) => t s)
      (EuclideanSpace.proj s) 0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ s
  have hL : ∀ c : ℝ, innerSL ℝ (c • EuclideanSpace.single s (1 : ℝ)) =
      c • (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    intro c
    ext v
    simp [EuclideanSpace.inner_single_left]
  simp_rw [logitPolicy_prob]
  fin_cases a
  · have h := hasDerivAt_sigmoid_zero.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) hproj
    simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ite_false]
    rw [logitGradient, ite_eq_right zero_ne_one, hL]
    exact h
  · have h := hasDerivAt_sigmoid.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 2)) hproj
    simp only [Fin.mk_one, Fin.isValue, ite_true]
    rw [logitGradient, ite_eq_left rfl, hL]
    exact h

theorem logitGradient_orth (s s' : Fin 2) (hss' : s ≠ s') (a a' : Fin 2) :
    inner ℝ (logitGradient s a) (logitGradient s' a') = 0 := by
  unfold logitGradient
  split_ifs <;> simp [real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, hss']

-- The vector of a state: `c / 4` times its unit vector.
theorem stateVector (c : ℝ) (s : Fin 2) :
    ∑ a, stochQValue (twoStates_stochastic c) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (logitPolicy 0) s a • logitGradient s a = (c / 4) • EuclideanSpace.single s 1 := by
  have hQ : ∀ a, stochQValue (twoStates_stochastic c) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) (logitPolicy 0) s a = (if a = 1 then c else 0) +
        1 / 2 * ∑ s', 1 / 2 * stochValue (twoStates c) (1 / 2) (twoStates_stochastic c)
          (by norm_num) (by norm_num) (logitPolicy 0) s' := fun a => rfl
  rw [Fin.sum_univ_two, hQ, hQ]
  simp only [logitGradient, smul_smul, ← add_smul]
  congr 1
  norm_num
  ring

theorem single_ne_zero (s : Fin 2) : EuclideanSpace.single s (1 : ℝ) ≠ 0 := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v s) h
  simp at this

-- Some state is reached.
theorem exists_reached (c : ℝ) : ∃ s : Fin 2, 0 < ∑ s₀, (fun _ => (1 / 2 : ℝ)) s₀ *
    occupancy (twoStates_stochastic c) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (logitPolicy 0) s₀ s := by
  by_contra h
  push Not at h
  have hsum : ∑ s : Fin 2, ∑ s₀, (fun _ => (1 / 2 : ℝ)) s₀ *
      occupancy (twoStates_stochastic c) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (logitPolicy 0) s₀ s = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, sum_occupancy]
    norm_num
  have hle := sum_nonpos fun s (_ : s ∈ (univ : Finset (Fin 2))) => h s
  linarith

theorem strict_ascent :
    0 < fderiv ℝ (fun t => policyObjective (twoStates_stochastic 1)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => 1 / 2) (logitPolicy t)) 0
      (∑ s, (1 : ℝ) • ∑ a, stochQValue (twoStates_stochastic 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (logitPolicy 0) s a • logitGradient s a) := by
  obtain ⟨-, -, h3, -⟩ := separate_parameters_ascent (twoStates_stochastic 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (μ := fun _ => 1 / 2) (fun _ => by norm_num)
    hasFDerivAt_logitPolicy logitGradient_orth (w := fun _ => 1) fun _ => zero_le_one
  obtain ⟨s, hs⟩ := exists_reached 1
  refine h3.mpr ⟨s, zero_lt_one, hs, ?_⟩
  rw [stateVector]
  exact smul_ne_zero (by norm_num) (single_ne_zero s)

theorem stationary :
    fderiv ℝ (fun t => policyObjective (twoStates_stochastic 0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun _ => 1 / 2) (logitPolicy t)) 0 = 0 := by
  obtain ⟨-, -, -, h4⟩ := separate_parameters_ascent (twoStates_stochastic 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (μ := fun _ => 1 / 2) (fun _ => by norm_num)
    hasFDerivAt_logitPolicy logitGradient_orth (w := fun _ => 1) fun _ => zero_le_one
  refine h4 (fun _ _ => zero_lt_one) ?_
  simp only [stateVector, zero_div, zero_smul, smul_zero, sum_const_zero]

/-! ### A shared parameter -/

theorem shared_half :
    forgetfulUpdate sharedEpisode (1 / 2) (1 / 2) = 1 ∧
      HasDerivAt (value sharedEpisode (1 / 2)) (-1) (1 / 2) ∧
      HasDerivAt (value sharedEpisode 1) (-1) (1 / 2) ∧
      climb (forgetfulUpdate sharedEpisode (1 / 2)) (1 / 4) (1 / 2) 2 = 1 := by
  have hu := (shared_parameter_worst (1 / 2)).2.2.2.1
  refine ⟨by rw [hu]; norm_num, (shared_parameter_worst (1 / 2)).2.2.1 _,
    (shared_parameter_worst 1).2.2.1 _, ?_⟩
  simp only [climb, hu]
  norm_num

end CSLibExtTest.MachineLearning.DiscountForgottenPolicyGradient
