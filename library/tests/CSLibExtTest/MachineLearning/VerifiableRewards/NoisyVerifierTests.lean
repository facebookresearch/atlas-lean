/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.NoisyVerifier

/-!
# Tests for reinforcement learning with a noisy verifier

* With no noise (`a = b = 0`), the mean noisy verdict is the true verdict, the objective is the
  success probability and the KL-regularized optimal policy does not change.
* With `a + b = 1`, the objective is the constant `a` and its gradient vanishes.
* One prompt, responses `false` and `true` with only `true` correct, the uniform reference policy,
  `a = b = 1/4` and `β = 1`: the optimal policy for the mean noisy verdicts `(1/4, 3/4)` puts
  `e^{1/2} / (e^{1/2} + 1)` on `true`, computed directly and as the optimal policy of the true
  verdict at the temperature `β / (1 - a - b) = 2`.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.NoisyVerifier

open Real Finset Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.VerifiableRewards
open scoped Gradient

/-! ### No noise -/

example {Z : Type*} (r : Z → Bool) (z : Z) :
    noisyReward 0 0 r z = if r z then 1 else 0 := by
  rw [noisyReward_eq]
  ring

example {Y : Type*} [Fintype Y] (r : Y → Bool) (ν : PMF Y) :
    ∑ y, (ν y).toReal * noisyReward 0 0 r y = ∑ y, (ν y).toReal * (if r y then 1 else 0) := by
  rw [sum_noisyReward]
  ring

example {X Y : Type*} [Fintype Y] (r : X × Y → Bool) (πref : X → PMF Y) (β : ℝ) :
    optimalPolicy (noisyReward 0 0 r) πref β =
      optimalPolicy (fun q => if r q then 1 else 0) πref β := by
  rw [optimalPolicy_noisyReward]
  norm_num

/-! ### A verifier that carries no signal -/

example {Y : Type*} [Fintype Y] (r : Y → Bool) (ν : PMF Y) (a : ℝ) :
    ∑ y, (ν y).toReal * noisyReward a (1 - a) r y = a := by
  rw [sum_noisyReward]
  ring

example {Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (r : Y → Bool) (p : E → PMF Y) (a : ℝ) (θ : E) :
    ∇ (fun θ' => ∑ y, (p θ' y).toReal * noisyReward a (1 - a) r y) θ = 0 := by
  rw [gradient_sum_noisyReward]
  norm_num

/-! ### A numerical tilt -/

private noncomputable def πref : Unit → PMF Bool := fun _ =>
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

private def verdict : Unit × Bool → Bool := fun q => q.2

private theorem πref_apply (b : Bool) : (πref () b).toReal = 1 / 2 := by
  simp [πref, PMF.ofFintype_apply]

private theorem value :
    exp (3 / 4) / (exp (3 / 4) + exp (1 / 4)) = exp (1 / 2) / (exp (1 / 2) + 1) := by
  have h : exp (3 / 4) = exp (1 / 2) * exp (1 / 4) := by rw [← exp_add]; norm_num
  rw [h, ← add_one_mul, mul_div_mul_right _ _ (exp_pos _).ne']

-- Directly: the mean noisy verdicts are `3/4` on `true` and `1/4` on `false`.
example : (optimalPolicy (noisyReward (1 / 4) (1 / 4) verdict) πref 1 () true).toReal =
    exp (1 / 2) / (exp (1 / 2) + 1) := by
  rw [optimalPolicy_toReal, partitionFunction, Fintype.sum_bool, πref_apply, πref_apply, ← value]
  simp only [noisyReward, verdict, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  norm_num
  ring

-- Through the temperature change: the true verdict at temperature `1 / (1 - 1/4 - 1/4) = 2`.
example : (optimalPolicy (noisyReward (1 / 4) (1 / 4) verdict) πref 1 () true).toReal =
    exp (1 / 2) / (exp (1 / 2) + 1) := by
  rw [optimalPolicy_noisyReward, optimalPolicy_toReal, partitionFunction, Fintype.sum_bool,
    πref_apply, πref_apply]
  simp only [verdict, ite_true, Bool.false_eq_true, ite_false]
  norm_num
  field_simp

end CSLibExtTest.MachineLearning.VerifiableRewards.NoisyVerifier
