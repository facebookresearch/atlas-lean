/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Sampling.KLRegularizedRejection

/-!
# Tests for rejection sampling from the KL-regularized optimal policy

* Two responses `true` and `false` under the uniform reference law, rewards `1` and `0`,
  `β = 1` and the bound `R = 1`, the largest reward: a round accepts with probability
  `(1 + exp (-1)) / 2`, the accepted response has the optimal law, and the acceptance
  probability is at most `exp (-KL)`.
* A constant reward `c` with the bound `R = c`: every proposal is accepted.
-/

namespace CSLibExtTest.MachineLearning.Sampling.KLRegularizedRejection

open Cslib.MachineLearning.Sampling Cslib.MachineLearning.KLRegularizedReward InformationTheory
open scoped ENNReal

/-- The uniform reference law on `Bool`, at the single prompt. -/
noncomputable def uniform : Unit → PMF Bool := fun _ =>
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- The reward `1` on `true` and `0` on `false`. -/
def reward : Unit × Bool → ℝ := fun p => if p.2 then 1 else 0

theorem reward_le (y : Bool) (_ : uniform () y ≠ 0) : reward ((), y) ≤ 1 := by
  cases y <;> simp [reward]

example : ∑' y, klRejectionTrial reward uniform 1 1 () (y, true) =
    ENNReal.ofReal ((1 + Real.exp (-1)) / 2) := by
  rw [(tsum_klRejectionTrial_true reward uniform one_pos () reward_le).1]
  congr 1
  simp [uniform, reward, ENNReal.toReal_inv]
  ring

example (y : Bool) :
    klRejectionTrial reward uniform 1 1 () (y, true) /
        ∑' y', klRejectionTrial reward uniform 1 1 () (y', true) =
      optimalPolicy reward uniform 1 () y :=
  (klRejectionTrial_output reward uniform one_pos () reward_le y).1

example : (∑' y, klRejectionTrial reward uniform 1 1 () (y, true)).toReal ≤
    Real.exp
      (-(klDiv (optimalPolicy reward uniform 1 ()).toMeasure (uniform ()).toMeasure).toReal) :=
  (toReal_tsum_klRejectionTrial_true_le reward uniform one_pos () reward_le).2.2.1

example {Y : Type*} [Fintype Y] (πref : Unit → PMF Y) (c β : ℝ) (hβ : 0 < β) :
    ∑' y, klRejectionTrial (fun _ => c) πref β c () (y, true) = 1 := by
  rw [(tsum_klRejectionTrial_true (fun _ => c) πref hβ () fun _ _ => le_rfl).1]
  simp only [sub_self, zero_div, Real.exp_zero, mul_one]
  have h := (πref ()).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => PMF.apply_ne_top _ y, h, ENNReal.toReal_one,
    ENNReal.ofReal_one]

end CSLibExtTest.MachineLearning.Sampling.KLRegularizedRejection
