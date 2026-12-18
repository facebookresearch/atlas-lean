/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.OffPolicyQLambda
public import CSLibExtTest.Algorithms.Lean.MDP.QBellmanFixedPointTests

/-!
# Tests for the off-policy Q(λ) operator

* At `λ = 0`, and at `γ = 0`, the operator is the Bellman operator `T^π`, for every process.
* The resolvent equation `offPolicyQLambda_eq_iff`, where the inverse is a true one, recovers
  `T^π` at `λ = 0` on any stochastic process, and the on-policy value of the two-state example at
  `λ = 1/2` and at the endpoint `λ = 1`.
* The rate of item 3 gives convergence of the iterates to the action value.
* On the two-state example of `QBellmanFixedPointTests` (one action, discount `1/2`, action value
  `qCoin`), the on-policy operator fixes `qCoin` at `λ = 1/2`, and at `λ = 1`, where the
  contraction factor is `0`, it sends every Q-function, here `0`, to `qCoin`.
* Off policy: on a two-state, two-action process with discount `1/2`, the target that takes each
  action with probability `1/2` and the behaviour that takes `true` with probability `3/4` are at
  `ℓ₁` distance `1/2 < (1 - γ) / (λ γ) = 1` at `λ = 1`, and the contraction factor is `1/2`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.OffPolicyQLambdaTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.QBellmanFixedPointTest
open Matrix

-- At `λ = 0` the operator is `T^π`, whatever the process, the discount and the policies.
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] (M : MDP S A ℝ)
    (γ : ℝ) (π μ : StochasticPolicy S A) (Q : S × A → ℝ) :
    offPolicyQLambda M γ 0 π μ Q = stochQBellman M γ π Q := by
  simp [offPolicyQLambda]

-- At `γ = 0`, so `λ γ = 0`, the operator is `T^π`, here the reward.
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] (M : MDP S A ℝ)
    (lam : ℝ) (π μ : StochasticPolicy S A) (Q : S × A → ℝ) :
    offPolicyQLambda M 0 lam π μ Q = stochQBellman M 0 π Q := by
  simp [offPolicyQLambda]

-- At the endpoint `λ = 1`, `γ = 1/2`, the resolvent equation characterizes the operator too: on
-- policy, `R^{π,π}_1 qCoin = qCoin`, as `(I - P^π / 2) (qCoin - qCoin) = 0 = T^π qCoin - qCoin`.
example : offPolicyQLambda coinMDP (1 / 2) 1 unitPolicy unitPolicy qCoin = qCoin := by
  rw [offPolicyQLambda_eq_iff coinMDP_stochastic (by norm_num) (by norm_num), sub_self,
    mulVec_zero, stochQBellman_qCoin, sub_self]

-- At `λ γ = 0` the resolvent equation reads `Q' - Q = T^π Q - Q`: the characterization gives
-- `R^{π,μ}_0 Q = T^π Q` on any stochastic process.
example {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] {M : MDP S A ℝ}
    (hM : M.Stochastic) (γ : ℝ) (π μ : StochasticPolicy S A) (Q : S × A → ℝ) :
    offPolicyQLambda M γ 0 π μ Q = stochQBellman M γ π Q := by
  rw [offPolicyQLambda_eq_iff hM (by simp) (by simp)]
  simp

-- The total-variation hypothesis of the on-policy case: `∑ a, |π(a | x) - π(a | x)| = 0`.
theorem onPolicy_dist (x : Bool) : ∑ a, |unitPolicy.prob x a - unitPolicy.prob x a| ≤ 0 := by
  simp

-- On policy at `λ = 1/2`, the action value `qCoin` is fixed: item 2 bounds the distance by
-- `η ‖qCoin - Q^π‖ = 0`.
example : offPolicyQLambda coinMDP (1 / 2) (1 / 2) unitPolicy unitPolicy qCoin = qCoin := by
  have h := (offPolicyQLambda_contraction coinMDP_stochastic (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) le_rfl unitPolicy unitPolicy
    onPolicy_dist (by norm_num)).2.1 qCoin
  rw [stochQValue_coin, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

-- The resolvent equation characterizes the operator: at `λ = 1/2` on policy, `qCoin` is a fixed
-- point, since `(I - λ γ P^π) (qCoin - qCoin) = 0 = T^π qCoin - qCoin`.
example : offPolicyQLambda coinMDP (1 / 2) (1 / 2) unitPolicy unitPolicy qCoin = qCoin := by
  rw [offPolicyQLambda_eq_iff coinMDP_stochastic (by norm_num) (by norm_num), sub_self,
    mulVec_zero, stochQBellman_qCoin, sub_self]

-- On policy at `λ = 1` the contraction factor is `γ / (1 - γ) * 0 = 0`, so the operator sends
-- every Q-function, here `0`, to the action value `qCoin`.
example : offPolicyQLambda coinMDP (1 / 2) 1 unitPolicy unitPolicy 0 = qCoin := by
  have h := (offPolicyQLambda_contraction coinMDP_stochastic (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) le_rfl le_rfl unitPolicy unitPolicy
    onPolicy_dist (by norm_num)).2.1 0
  rw [stochQValue_coin] at h
  norm_num at h
  exact sub_eq_zero.1 h

/-- Two states, two actions, every transition `1/2`, reward `1` for the action `true`. -/
noncomputable def twoActionMDP : MDP Bool Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1 / 2

theorem twoActionMDP_stochastic : twoActionMDP.Stochastic :=
  ⟨fun _ _ _ => by norm_num [twoActionMDP], fun _ _ => by norm_num [twoActionMDP]⟩

/-- The target policy: each action with probability `1/2`. -/
noncomputable def uniformPolicy : StochasticPolicy Bool Bool :=
  StochasticPolicy.mix (1 / 2) (by norm_num) (by norm_num) (StochasticPolicy.ofDet fun _ => true)
    (StochasticPolicy.ofDet fun _ => false)

/-- The behaviour policy: `true` with probability `3/4`, `false` with probability `1/4`. -/
noncomputable def biasedPolicy : StochasticPolicy Bool Bool :=
  StochasticPolicy.mix (1 / 4) (by norm_num) (by norm_num) (StochasticPolicy.ofDet fun _ => true)
    (StochasticPolicy.ofDet fun _ => false)

-- The two policies are at `ℓ₁` distance `1/4 + 1/4 = 1/2` at every state.
theorem uniform_biased_dist (x : Bool) :
    ∑ a, |uniformPolicy.prob x a - biasedPolicy.prob x a| ≤ 1 / 2 := by
  simp only [uniformPolicy, biasedPolicy, StochasticPolicy.mix_prob, StochasticPolicy.ofDet_prob,
    Fintype.sum_bool]
  norm_num [abs_of_neg, abs_of_pos]

-- Off policy at `λ = 1`, `γ = 1/2` and `ε = 1/2 < (1 - γ) / (λ γ) = 1`: the factor is
-- `η = (1/2) / (1 - 1/2) * (1 - 1 + 1/2) = 1/2`, and every Q-function is brought closer to the
-- target's action value by that factor.
example (Q : Bool × Bool → ℝ) :
    ‖offPolicyQLambda twoActionMDP (1 / 2) 1 uniformPolicy biasedPolicy Q -
        Function.uncurry (stochQValue twoActionMDP_stochastic (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) uniformPolicy)‖ ≤
      1 / 2 * ‖Q - Function.uncurry (stochQValue twoActionMDP_stochastic
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) uniformPolicy)‖ := by
  have h := (offPolicyQLambda_contraction twoActionMDP_stochastic
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1) le_rfl
    (by norm_num : (0 : ℝ) ≤ 1 / 2) uniformPolicy biasedPolicy uniform_biased_dist
    (by norm_num)).2.1 Q
  norm_num at h ⊢
  exact h

-- Item 3 with `η < 1` (item 1): the iterates converge to the target's action value.
example (Q : Bool × Bool → ℝ) :
    Filter.Tendsto (fun k : ℕ => ‖(offPolicyQLambda twoActionMDP (1 / 2) 1 uniformPolicy
        biasedPolicy)^[k] Q - Function.uncurry (stochQValue twoActionMDP_stochastic
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) uniformPolicy)‖)
      Filter.atTop (nhds 0) := by
  obtain ⟨hη1, -, hrate⟩ := offPolicyQLambda_contraction twoActionMDP_stochastic
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1) le_rfl
    (by norm_num : (0 : ℝ) ≤ 1 / 2) uniformPolicy biasedPolicy uniform_biased_dist
    (by norm_num)
  exact (hrate Q).trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hη1)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.OffPolicyQLambdaTest
