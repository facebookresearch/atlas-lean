/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
public meta import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Finite POMDP tests

A two-state, one-action, two-observation tiger-style POMDP over `ℝ`: the state never changes,
the observation reports it with probability `3/4`, and the reward is `1` in the first state and
`0` in the second. The fixtures check that the model is stochastic, that the trajectory weights
of one step are the products the definition prescribes and sum to one, that the finite-horizon
value of one step from a uniform belief is the mean reward `1/2`. The values over a general
horizon and the discounted value are not checked here.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.MDP.PartiallyObservable

open Cslib.Algorithms.Lean.MarkovDecision

/-- Two states, one action, two observations: the state is fixed, the observation agrees with it
three times in four, and the reward is `1` in the first state. -/
noncomputable def tiger : POMDP (Fin 2) Unit (Fin 2) ℝ where
  reward s _ := if s = 0 then 1 else 0
  prob s _ s' := if s = s' then 1 else 0
  obs _ s' o := if s' = o then 3 / 4 else 1 / 4

/-- The uniform belief on the two states. -/
noncomputable def uniform : Fin 2 → ℝ := fun _ => 1 / 2

/-- The only policy there is: the single action, with probability one. -/
noncomputable def onlyPolicy : ObsPolicy Unit (Fin 2) where
  actionLaw _ _ := PMF.pure ()

theorem tiger_stochastic : tiger.Stochastic := by
  refine ⟨⟨fun s _ s' => ?_, fun s _ => ?_⟩, fun _ s' o => ?_, fun _ s' => ?_⟩
  · simp only [tiger]; split <;> norm_num
  · simp only [tiger]; fin_cases s <;> norm_num [Fin.sum_univ_succ]
  · simp only [tiger]; split <;> norm_num
  · simp only [tiger]; fin_cases s' <;> norm_num [Fin.sum_univ_succ]

theorem uniform_isBelief : (∀ s, 0 ≤ uniform s) ∧ ∑ s, uniform s = 1 := by
  refine ⟨fun _ => by norm_num [uniform], ?_⟩
  norm_num [uniform, Fin.sum_univ_succ]

/-- One step from the first state, agreeing observation: `1/2 · 1 · 1 · 3/4`. -/
theorem weight_one_step :
    tiger.weight uniform onlyPolicy 1 ((0 : Fin 2), (), (0 : Fin 2), (0 : Fin 2)) = 3 / 8 := by
  norm_num [POMDP.weight, tiger, uniform, onlyPolicy, Trajectory.last]

/-- The weights of the four one-step trajectories sum to one. -/
theorem sum_weight_one : ∑ τ : Trajectory (Fin 2) Unit (Fin 2) 1,
    tiger.weight uniform onlyPolicy 1 τ = 1 :=
  POMDP.sum_weight tiger onlyPolicy tiger_stochastic uniform_isBelief.2 1

/-- From the uniform belief the one step earns the mean reward `1/2`. -/
theorem finiteHorizonValue_one : tiger.finiteHorizonValue uniform onlyPolicy 1 = 1 / 2 := by
  simp only [POMDP.finiteHorizonValue, POMDP.weight, tiger, uniform, onlyPolicy,
    Trajectory.stateAt, Trajectory.actionAt, Trajectory.last, PMF.pure_apply]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ]

end CSLibExtTest.Algorithms.Lean.MDP.PartiallyObservable
