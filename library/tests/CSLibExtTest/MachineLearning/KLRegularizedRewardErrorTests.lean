/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.KLRegularizedRewardError
import Mathlib.Tactic

/-!
# Tests for the cost of a misestimated reward under KL regularization

* With the true reward as the estimate, the loss is `0`.
* With the reward `0` and the estimate `1` on the second of two responses, the loss at `β = 1`
  is at most `1/8`.
* Adding a function of the prompt to the estimate changes neither the tilted policy nor the loss.
* The estimate `r + ε sin r`, within `ε` of the true reward `r`, loses at most
  `min (2 ε) (ε² / (2 β))`.
-/

open Cslib.MachineLearning Cslib.MachineLearning.KLRegularizedReward

namespace CSLibExtTest.MachineLearning.KLRegularizedRewardError

private noncomputable def uniform2 : Unit → PMF (Fin 2) := fun _ =>
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- The reward `0`. -/
private def r0 : Unit × Fin 2 → ℝ := fun _ => 0

/-- The estimate `1` on the second response and `0` on the first. -/
private noncomputable def r1 : Unit × Fin 2 → ℝ := fun p => if p.2 = 1 then 1 else 0

/-- With the true reward as the estimate, the loss at a prompt is `0`. -/
example {X Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X) :
    promptObjective r πref β x (optimalPolicy r πref β x) -
      promptObjective r πref β x (optimalPolicy r πref β x) ≤ 0 := by
  obtain ⟨-, heq, hle⟩ := promptObjective_optimalPolicy_sub_le r r πref hβ x (a := 0) (b := 0)
    fun y _ => by simp
  rw [heq, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact hle.trans (by simp)

/-- With the reward `0` and the estimate `1` on the second response, the loss at `β = 1` is at
most `1/8`. -/
example : promptObjective r0 uniform2 1 () (optimalPolicy r0 uniform2 1 ()) -
    promptObjective r0 uniform2 1 () (optimalPolicy r1 uniform2 1 ()) ≤ ((1 / 8 : ℝ) : EReal) := by
  obtain ⟨-, heq, hle⟩ := promptObjective_optimalPolicy_sub_le r0 r1 uniform2 one_pos ()
    (a := 0) (b := 1) fun y _ => by
      fin_cases y <;> simp [r0, r1]
  rw [heq, EReal.coe_le_coe_iff]
  refine hle.trans ?_
  norm_num

/-- Adding a function of the prompt to the estimate leaves the tilted policy, hence the loss,
unchanged. -/
example {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF X) (r rh : X × Y → ℝ) (c : X → ℝ) (πref : X → PMF Y) (β : ℝ) :
    objective ρ r πref β (optimalPolicy r πref β) -
        objective ρ r πref β (optimalPolicy (fun z => rh z + c z.1) πref β) =
      objective ρ r πref β (optimalPolicy r πref β) -
        objective ρ r πref β (optimalPolicy rh πref β) := by
  rw [optimalPolicy_eq_of_rewardSetoid (r := fun z => rh z + c z.1) (r' := rh)
    (rewardSetoid_apply.2 ⟨c, fun x y => by ring⟩) πref β]

/-- The estimate `r + ε sin r`, within `ε` of the true reward everywhere, loses at most
`min (2 ε) (ε² / (2 β))`. -/
example {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF X) (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 ≤ ε) :
    objective ρ r πref β (optimalPolicy r πref β) -
        objective ρ r πref β (optimalPolicy (fun z => r z + ε * Real.sin (r z)) πref β) ≤
      ((min (2 * ε) (ε ^ 2 / (2 * β)) : ℝ) : EReal) :=
  objective_optimalPolicy_sub_le_of_abs_le ρ r _ πref hβ fun x y => by
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
    exact mul_le_of_le_one_right hε (Real.abs_sin_le_one _)

end CSLibExtTest.MachineLearning.KLRegularizedRewardError
