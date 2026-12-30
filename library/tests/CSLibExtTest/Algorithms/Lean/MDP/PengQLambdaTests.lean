/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PengQLambda

/-!
# Tests for Peng's Q(λ) evaluation operator

* With `λ = 0` the operator is one Bellman step of the target policy, and with `λ = 1` it sends
  every Q-function to the action value of the behaviour policy.
* A one-state example with two actions: action `true` earns `1`, action `false` earns `0`, and
  both return to the state; the discount is `1/2`. The target policy always plays `true` and the
  behaviour policy always plays `false`. With `λ = 1/2` the mixture policy plays each action with
  probability `1/2`, and its action value, `3/2` for `true` and `1/2` for `false`, is a fixed point
  of the operator. The action value of the target policy, `2` for `true` and `1` for `false`, is
  not: Peng's operator is biased off-policy.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.PengQLambdaTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Matrix

/-! ### The two extreme values of λ -/

section Extremes

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

-- With `λ = 0` the operator is the Bellman operator of the target policy.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ π : StochasticPolicy S A)
    (Q : S × A → ℝ) :
    pengQLambda hM hγ0 hγ1 le_rfl zero_le_one μ π Q = stochQBellman M γ π Q := by
  rw [eq_comm, (pengQLambda_spec hM hγ0 hγ1 le_rfl zero_le_one μ π).1, stochQBellman]
  funext p
  simp

-- With `λ = 1` the operator sends every Q-function to the action value of the behaviour policy.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ π : StochasticPolicy S A)
    (Q : S × A → ℝ) :
    pengQLambda hM hγ0 hγ1 zero_le_one le_rfl μ π Q =
      Function.uncurry (stochQValue hM hγ0 hγ1 μ) := by
  refine (stochQValue_unique_fixedPoint hM hγ0 hγ1 μ).2.1 _ ?_
  have h := ((pengQLambda_spec hM hγ0 hγ1 zero_le_one le_rfl μ π).1 Q _).1 rfl
  conv_rhs => rw [h]
  rw [stochQBellman]
  funext p
  simp

end Extremes

/-! ### A one-state example where the fixed point is not the target's action value -/

/-- One state and two actions: action `true` earns `1`, action `false` earns `0`. -/
noncomputable def loopMDP : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

theorem loopMDP_stochastic : loopMDP.Stochastic :=
  ⟨fun _ _ _ => by norm_num [loopMDP], fun _ _ => by simp [loopMDP]⟩

/-- The target policy always plays `true`. -/
noncomputable def playTrue : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ => true

/-- The behaviour policy always plays `false`. -/
noncomputable def playFalse : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ => false

private theorem half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem half_le_one' : (1 / 2 : ℝ) ≤ 1 := by norm_num
private theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num

-- The mixture plays each action with probability `1/2`.
private theorem mix_prob_half (s : Unit) (a : Bool) :
    (StochasticPolicy.mix (1 / 2) half_nonneg' half_le_one' playTrue playFalse).prob s a =
      1 / 2 := by
  rw [StochasticPolicy.mix_prob]
  cases a <;> simp [playTrue, playFalse, StochasticPolicy.ofDet_prob]
  norm_num

/-- The action value of the mixture: `3/2` for `true` and `1/2` for `false`. -/
noncomputable def qMix (p : Unit × Bool) : ℝ := if p.2 then 3 / 2 else 1 / 2

/-- The action value of the target policy: `2` for `true` and `1` for `false`. -/
noncomputable def qTarget (p : Unit × Bool) : ℝ := if p.2 then 2 else 1

private theorem qMix_eq :
    qMix = Function.uncurry (stochQValue loopMDP_stochastic half_nonneg' half_lt_one'
      (StochasticPolicy.mix (1 / 2) half_nonneg' half_le_one' playTrue playFalse)) := by
  refine (stochQValue_unique_fixedPoint loopMDP_stochastic half_nonneg' half_lt_one' _).2.1
    qMix ?_
  funext p
  rw [stochQBellman_apply]
  rcases p with ⟨_, _ | _⟩ <;>
    simp [qValue, loopMDP, StochasticPolicy.expect, mix_prob_half, qMix] <;> norm_num

-- The action value of the mixture is a fixed point of Peng's operator.
example : pengQLambda loopMDP_stochastic half_nonneg' half_lt_one' half_nonneg' half_le_one'
    playFalse playTrue qMix = qMix :=
  ((pengQLambda_spec loopMDP_stochastic half_nonneg' half_lt_one' half_nonneg' half_le_one'
    playFalse playTrue).2.1 qMix).2 qMix_eq

-- `qTarget` is the action value of the target policy.
example : qTarget = Function.uncurry (stochQValue loopMDP_stochastic half_nonneg' half_lt_one'
    playTrue) := by
  refine (stochQValue_unique_fixedPoint loopMDP_stochastic half_nonneg' half_lt_one' _).2.1
    qTarget ?_
  funext p
  rw [stochQBellman_apply]
  rcases p with ⟨_, _ | _⟩ <;>
    simp [qValue, loopMDP, StochasticPolicy.expect, playTrue, StochasticPolicy.ofDet_prob,
      qTarget]
  norm_num

-- The action value of the target policy is not a fixed point of Peng's operator.
example : pengQLambda loopMDP_stochastic half_nonneg' half_lt_one' half_nonneg' half_le_one'
    playFalse playTrue qTarget ≠ qTarget := by
  rw [Ne, (pengQLambda_spec loopMDP_stochastic half_nonneg' half_lt_one' half_nonneg'
    half_le_one' playFalse playTrue).2.1 qTarget, ← qMix_eq]
  intro h
  have := congrFun h ((), true)
  norm_num [qTarget, qMix] at this

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.PengQLambdaTest
