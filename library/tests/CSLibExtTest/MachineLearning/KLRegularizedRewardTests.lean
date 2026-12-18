/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedReward

import Mathlib.Probability.ProbabilityMassFunction.Monad
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym

/-!
# KL-regularized reward objective tests

Checks of the conventions of `objective` with one or two prompts and two responses: the
reference policy itself scores its expected reward; a policy that charges a response the
reference policy does not scores `-∞` for `β > 0` but its expected reward for `β = 0`, since
`0 · ∞ = 0`; and a prompt of probability zero does not count, whatever the policy does there.
-/

namespace Cslib.MachineLearning.KLRegularizedReward

open MeasureTheory

-- The point mass at `true` is not absolutely continuous with respect to the one at `false`.
private theorem not_pure_true_ac_pure_false :
    ¬ (PMF.pure true).toMeasure ≪ (PMF.pure false).toMeasure := by
  rw [PMF.toMeasure_absolutelyContinuous_iff, PMF.support_pure, PMF.support_pure]
  simp

-- The reference policy scores its expected reward: its divergence from itself is `0`.
example (r : Unit × Bool → ℝ) (β : ℝ) :
    objective (PMF.pure ()) r (fun _ => PMF.pure false) β (fun _ => PMF.pure false) =
      r ((), false) := by
  rw [objective_eq_coe_sum _ _ _ _ _ fun _ _ => Measure.AbsolutelyContinuous.rfl]
  simp [PMF.pure_apply]

-- A policy that charges a response the reference policy does not scores `-∞` for `β > 0`.
example (r : Unit × Bool → ℝ) {β : ℝ} (hβ : 0 < β) :
    objective (PMF.pure ()) r (fun _ => PMF.pure false) β (fun _ => PMF.pure true) = ⊥ := by
  refine not_bot_lt_iff.1 fun h => not_pure_true_ac_pure_false ?_
  exact (bot_lt_objective_iff _ _ _ _ hβ).1 h () (by simp)

-- For `β = 0` the same policy scores its expected reward, as `0 · ∞ = 0`.
example (r : Unit × Bool → ℝ) :
    objective (PMF.pure ()) r (fun _ => PMF.pure false) 0 (fun _ => PMF.pure true) =
      r ((), true) := by
  simp [objective, promptObjective, PMF.pure_apply]

-- A prompt of probability zero does not count: the policy below charges a response that the
-- reference policy does not at the prompt `true`, which `ρ = pure false` never draws.
example (r : Bool × Bool → ℝ) {β : ℝ} (hβ : 0 < β) :
    ⊥ < objective (PMF.pure false) r (fun _ => PMF.pure false) β
      (fun x => if x then PMF.pure true else PMF.pure false) := by
  rw [bot_lt_objective_iff _ _ _ _ hβ]
  rintro (_ | _) hx
  · exact Measure.AbsolutelyContinuous.rfl
  · simp [PMF.pure_apply] at hx

-- At a prompt that `ρ` draws, the same policy scores `-∞`.
example (r : Bool × Bool → ℝ) {β : ℝ} (hβ : 0 < β) :
    objective (PMF.pure true) r (fun _ => PMF.pure false) β
      (fun x => if x then PMF.pure true else PMF.pure false) = ⊥ := by
  refine not_bot_lt_iff.1 fun h => not_pure_true_ac_pure_false ?_
  exact (bot_lt_objective_iff _ _ _ _ hβ).1 h true (by simp)

-- For `β ≥ 0` every policy scores less than `∞`.
example (ρ : PMF Bool) (r : Bool × Bool → ℝ) (πref π : Bool → PMF Bool) :
    objective ρ r πref 0 π < ⊤ :=
  objective_lt_top ρ r πref π le_rfl

end Cslib.MachineLearning.KLRegularizedReward
