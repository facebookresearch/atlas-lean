/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.RewardReparameterization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for rewards and preferences through the KL-regularized optimal policy

One prompt, two responses, the uniform reference policy, $\beta = 1$, and the reward $0$ on the
first response and $\log 3$ on the second, whose partition function is $2$.

* The implicit reward of the optimal policy is the reward minus $\log 2$.
* The optimal policy is the optimal policy of its own implicit reward.
* The Bradley–Terry preference of the second response over the first, $3/4$, is the logistic
  function of the difference $\log 3$ of the implicit rewards of the optimal policy.
-/

namespace CSLibExtTest.MachineLearning.RewardReparameterization

open Cslib.MachineLearning Cslib.MachineLearning.KLRegularizedReward

-- The uniform reference policy on two responses, at the single prompt.
private noncomputable abbrev u : Unit → PMF (Fin 2) := fun _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

-- The reward `0` on the first response and `log 3` on the second.
private noncomputable abbrev r : Unit × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then 0 else Real.log 3

private theorem u_ne_zero (x : Unit) (y : Fin 2) : u x y ≠ 0 := by
  simp [u]

private theorem partitionFunction_r : partitionFunction r u 1 () = 2 := by
  simp [partitionFunction, Fin.sum_univ_two, u, r, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- The implicit reward of the optimal policy is the reward minus $\log 2$. -/
example (y : Fin 2) :
    implicitReward 1 (optimalPolicy r u 1) u ((), y) = r ((), y) - Real.log 2 := by
  rw [implicitReward_optimalPolicy r u one_ne_zero (u_ne_zero () y), partitionFunction_r, one_mul]

/-- The optimal policy is the optimal policy of its own implicit reward. The example assumes
nothing; the positivity of the policies is proved. -/
example : optimalPolicy (implicitReward 1 (optimalPolicy r u 1) u) u 1 = optimalPolicy r u 1 := by
  have h := implicitReward_optimalPolicy_spec u one_ne_zero u_ne_zero
  exact (h.2.2.2.2 (optimalPolicy r u 1) (h.2.1 r).1).2

/-- The Bradley–Terry preference of the second response over the first is $3/4$, the logistic
function of the difference $\log 3$ of the implicit rewards of the optimal policy. -/
example : bradleyTerry r () 1 0 = Real.sigmoid (Real.log 3) ∧ bradleyTerry r () 1 0 = 3 / 4 := by
  have h := (bradleyTerry_plackettLuce_implicitReward_optimalPolicy r u one_ne_zero).1
    (bradleyTerry r) rfl () 1 0 (u_ne_zero () 1) (u_ne_zero () 0)
  have hdiff : implicitReward 1 (optimalPolicy r u 1) u ((), 1) -
      implicitReward 1 (optimalPolicy r u 1) u ((), 0) = Real.log 3 := by
    rw [implicitReward_optimalPolicy r u one_ne_zero (u_ne_zero () 1),
      implicitReward_optimalPolicy r u one_ne_zero (u_ne_zero () 0)]
    simp [r]
  refine ⟨h.trans (by rw [hdiff]), ?_⟩
  rw [bradleyTerry]
  simp [r, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

end CSLibExtTest.MachineLearning.RewardReparameterization
