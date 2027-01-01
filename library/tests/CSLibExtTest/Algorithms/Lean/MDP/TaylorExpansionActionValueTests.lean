/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.TaylorExpansionActionValue

/-!
# Tests for the Taylor expansion of action values in the policy

* When the two policies agree, the correction operator vanishes, and the expansion of order `0`
  reads `Q^π - Q^μ = B Q^π` in general.
* A one-state example with two actions: action `true` earns `1`, action `false` earns `0`, both
  return to the state, and the discount is `1/2`. The target policy always plays `true`, with action
  values `2` and `1`; the behaviour policy plays `true` with probability `3/4`, with action values
  `7/4` and `3/4`. The correction `B Q^π` is the constant `1/4`, and the `ℓ¹` distance between the
  two policies is `1/2`, so the bound of order `0` is `(1/2) ‖Q^π‖ = 1`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.TaylorExpansionActionValueTest

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Matrix

/-! ### General facts -/

section General

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {M : MDP S A ℝ} {γ : ℝ}

-- When the two policies agree, the correction operator is zero.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π : StochasticPolicy S A)
    (c : S × A → ℝ) : taylorCorrection hM hγ0 hγ1 π π c = 0 := by
  rw [taylorCorrection, sub_self, zero_mulVec, smul_zero,
    show (0 : S × A → ℝ) = fun _ => 0 from rfl, mrpValue_const, zero_div]

-- The expansion of order `0`: `Q^π - Q^μ = B Q^π`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (π μ : StochasticPolicy S A) :
    Function.uncurry (stochQValue hM hγ0 hγ1 π) - Function.uncurry (stochQValue hM hγ0 hγ1 μ) =
      taylorCorrection hM hγ0 hγ1 π μ (Function.uncurry (stochQValue hM hγ0 hγ1 π)) := by
  have h := (stochQValue_taylor_expansion hM hγ0 hγ1 π μ (ε := 2)
    (fun x => by
      calc ∑ b, |π.prob x b - μ.prob x b| ≤ ∑ b, (π.prob x b + μ.prob x b) :=
            Finset.sum_le_sum fun b _ => (abs_sub _ _).trans (by
              rw [abs_of_nonneg (π.prob_nonneg x b), abs_of_nonneg (μ.prob_nonneg x b)])
        _ = 2 := by
            rw [Finset.sum_add_distrib, StochasticPolicy.sum_prob, StochasticPolicy.sum_prob]
            norm_num) 0).1
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq,
    Function.iterate_one] at h
  rw [sub_eq_iff_eq_add', ← h]

end General

/-! ### A one-state example -/

/-- One state and two actions: action `true` earns `1`, action `false` earns `0`. -/
noncomputable def loopMDP : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

theorem loopMDP_stochastic : loopMDP.Stochastic :=
  ⟨fun _ _ _ => by norm_num [loopMDP], fun _ _ => by simp [loopMDP]⟩

/-- The policy that always plays `true`. -/
noncomputable def playTrue : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ => true

/-- The policy that always plays `false`. -/
noncomputable def playFalse : StochasticPolicy Unit Bool := StochasticPolicy.ofDet fun _ => false

private theorem half_nonneg' : (0 : ℝ) ≤ 1 / 2 := by norm_num
private theorem half_lt_one' : (1 / 2 : ℝ) < 1 := by norm_num
theorem quarter_nonneg : (0 : ℝ) ≤ 1 / 4 := by norm_num
theorem quarter_le_one : (1 / 4 : ℝ) ≤ 1 := by norm_num

/-- The behaviour policy: `true` with probability `3/4`, `false` with probability `1/4`. -/
noncomputable def behaviour : StochasticPolicy Unit Bool :=
  StochasticPolicy.mix (1 / 4) quarter_nonneg quarter_le_one playTrue playFalse

private theorem behaviour_prob (s : Unit) (a : Bool) :
    behaviour.prob s a = if a then 3 / 4 else 1 / 4 := by
  rw [behaviour, StochasticPolicy.mix_prob]
  cases a <;> simp [playTrue, playFalse, StochasticPolicy.ofDet_prob]
  norm_num

private theorem playTrue_prob (s : Unit) (a : Bool) :
    playTrue.prob s a = if a then 1 else 0 := by
  cases a <;> simp [playTrue, StochasticPolicy.ofDet_prob]

/-- The action values of the target policy: `2` for `true` and `1` for `false`. -/
noncomputable def qTarget (p : Unit × Bool) : ℝ := if p.2 then 2 else 1

/-- The action values of the behaviour policy: `7/4` for `true` and `3/4` for `false`. -/
noncomputable def qBehaviour (p : Unit × Bool) : ℝ := if p.2 then 7 / 4 else 3 / 4

private theorem qTarget_eq :
    Function.uncurry (stochQValue loopMDP_stochastic half_nonneg' half_lt_one' playTrue) =
      qTarget := by
  refine ((stochQValue_unique_fixedPoint loopMDP_stochastic half_nonneg' half_lt_one' _).2.1
    qTarget ?_).symm
  funext p
  rw [stochQBellman_apply]
  rcases p with ⟨_, _ | _⟩ <;>
    simp [qValue, loopMDP, StochasticPolicy.expect, playTrue_prob, qTarget]
  norm_num

private theorem qBehaviour_eq :
    Function.uncurry (stochQValue loopMDP_stochastic half_nonneg' half_lt_one' behaviour) =
      qBehaviour := by
  refine ((stochQValue_unique_fixedPoint loopMDP_stochastic half_nonneg' half_lt_one' _).2.1
    qBehaviour ?_).symm
  funext p
  rw [stochQBellman_apply]
  rcases p with ⟨_, _ | _⟩ <;>
    simp [qValue, loopMDP, StochasticPolicy.expect, behaviour_prob, qBehaviour] <;> norm_num

-- The two policies are at `ℓ¹` distance `1/2`.
private theorem dist_policies (x : Unit) :
    ∑ b, |playTrue.prob x b - behaviour.prob x b| ≤ 1 / 2 := by
  simp [playTrue_prob, behaviour_prob]
  norm_num [abs_of_nonneg, abs_of_nonpos]

-- The correction of the target's action values is the constant `1/4`, and the bound of order `0`
-- is `(1/2) ‖Q^π‖`.
example :
    taylorCorrection loopMDP_stochastic half_nonneg' half_lt_one' playTrue behaviour qTarget =
        (fun _ => 1 / 4) ∧
      ‖taylorCorrection loopMDP_stochastic half_nonneg' half_lt_one' playTrue behaviour
          qTarget‖ ≤ 1 / 2 * ‖qTarget‖ := by
  obtain ⟨h1, h2⟩ := stochQValue_taylor_expansion loopMDP_stochastic half_nonneg' half_lt_one'
    playTrue behaviour dist_policies 0
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Function.iterate_zero, id_eq,
    Function.iterate_one, pow_one, qTarget_eq, qBehaviour_eq] at h1 h2
  refine ⟨?_, by convert h2 using 2; norm_num⟩
  funext p
  have := congrFun h1 p
  rcases p with ⟨_, _ | _⟩ <;> simp [qTarget, qBehaviour] at this ⊢ <;> linarith

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.TaylorExpansionActionValueTest
