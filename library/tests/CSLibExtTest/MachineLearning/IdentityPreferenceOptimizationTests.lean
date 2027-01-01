/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.IdentityPreferenceOptimization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for the identity preference optimization losses

One prompt, two responses, uniform behavior and reference policies, and the complementary
preferences in which the first response beats the second (each response ties with itself).

* The total preferences over the behavior policy are $3/4$ and $1/4$.
* The reference policy has log-ratio gap $0$, root-finding loss $1/8$ and population loss $1/2$ at
  $\tau = 1$; the constant of the theorem is $3/8$, the difference of the two losses.
* One recorded comparison, the first response preferred, gives the reference policy the sampled
  loss $1/4$ at $\tau = 1$, and the symmetrized loss $1/2$.
* The two-action example: the tilted total-preference policy gives the first response probability
  $\sigma(1/(2\tau))$ for every real $\tau$; when $\tau>0$ it maximizes the IPO objective, and
  its root-finding loss is $0$.
-/

namespace CSLibExtTest.MachineLearning.IdentityPreferenceOptimization

open Cslib.MachineLearning Cslib.MachineLearning.IdentityPreferenceOptimization
  Cslib.MachineLearning.PsiPreferenceOptimization

-- The uniform policy on two responses, at the single prompt.
private noncomputable abbrev u : Unit → PMF (Fin 2) := fun _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

-- The first response beats the second; each response ties with itself.
private noncomputable abbrev pref : Unit → Fin 2 → Fin 2 → ℝ :=
  fun _ y y' ↦ if y = y' then 1 / 2 else if y = 0 then 1 else 0

private theorem u_toReal (y : Fin 2) : (u () y).toReal = 1 / 2 := by
  simp [u]

private theorem totalPreference_zero : totalPreference pref u ((), 0) = 3 / 4 := by
  simp only [totalPreference, Fin.sum_univ_two, u_toReal, pref]
  norm_num

private theorem totalPreference_one : totalPreference pref u ((), 1) = 1 / 4 := by
  simp only [totalPreference, Fin.sum_univ_two, u_toReal, pref]
  norm_num

private theorem logRatioGap_u (y y' : Fin 2) : logRatioGap u () (u ()) y y' = 0 := by
  simp [logRatioGap]

/-- The total preferences over the behavior policy are $3/4$ and $1/4$. -/
example : totalPreference pref u ((), 0) = 3 / 4 ∧ totalPreference pref u ((), 1) = 1 / 4 :=
  ⟨totalPreference_zero, totalPreference_one⟩

/-- At $\tau = 1$ the reference policy has root-finding loss $1/8$. -/
example : rootFindingLoss pref u u 1 () (u ()) = 1 / 8 := by
  simp only [rootFindingLoss, Fin.sum_univ_two, u_toReal, logRatioGap_u, totalPreference_zero,
    totalPreference_one]
  norm_num

/-- At $\tau = 1$ the reference policy has population loss $1/2$. -/
example : populationLoss pref u u 1 () (u ()) = 1 / 2 := by
  simp only [populationLoss, Fin.sum_univ_two, u_toReal, logRatioGap_u, pref]
  norm_num

/-- The constant of the theorem is $3/8$: the population loss is the root-finding loss plus
$3/8$. The example assumes nothing; the complementarity and the positivity of the policies are
proved. -/
example : populationLoss pref u u 1 () (u ()) = rootFindingLoss pref u u 1 () (u ()) + 3 / 8 := by
  have hpos : ∀ y, u () y ≠ 0 := fun y ↦ by simp [u]
  have hp : ∀ y y', pref () y' y = 1 - pref () y y' := by
    intro y y'
    fin_cases y <;> fin_cases y' <;> norm_num [pref]
  rw [populationLoss_eq_rootFindingLoss_add pref u u 1 () hp (fun y _ ↦ hpos y)
    (fun y _ ↦ hpos y)]
  congr 1
  simp only [Fin.sum_univ_two, u_toReal, totalPreference_zero, totalPreference_one, pref]
  norm_num

/-- One comparison, the first response preferred to the second: at $\tau = 1$ the reference policy
has sampled loss $1/4$. -/
example : sampledLoss u u 1 (fun _ : Fin 1 ↦ ((), (0 : Fin 2), (1 : Fin 2))) = 1 / 4 := by
  simp only [sampledLoss, logRatioGap_u, Fin.sum_univ_one]
  norm_num

/-- One comparison: at $\tau = 1$ the symmetrized empirical population loss of the reference
policy is the sampled loss $1/4$ plus $1/4$. The example assumes nothing. -/
example : sampledLoss u u 1 (fun _ : Fin 1 ↦ ((), (0 : Fin 2), (1 : Fin 2))) + 1 / (4 * 1 ^ 2) =
    1 / 2 := by
  rw [← symmetrized_eq_sampledLoss_add]
  simp only [logRatioGap_u, Fin.sum_univ_one]
  norm_num

/-- The two-action example: the tilted total-preference policy gives the first response probability
$\sigma(1/(2\tau))$ for every real $\tau$; when $\tau>0$ it maximizes the IPO objective. The
example assumes nothing. -/
example (τ : ℝ) : (KLRegularizedReward.optimalPolicy (totalPreference pref u) u τ () 0).toReal =
    Real.sigmoid (1 / (2 * τ)) := by
  rw [KLRegularizedReward.optimalPolicy_toReal, KLRegularizedReward.partitionFunction]
  simp only [Fin.sum_univ_two, u_toReal]
  have h0 : totalPreference pref u ((), (0 : Fin 2)) = 3 / 4 := totalPreference_zero
  have h1 : totalPreference pref u ((), (1 : Fin 2)) = 1 / 4 := totalPreference_one
  rw [h0, h1, Real.sigmoid_def]
  have he : Real.exp (1 / 4 / τ) = Real.exp (3 / 4 / τ) * Real.exp (-(1 / (2 * τ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have hpos := Real.exp_pos (3 / 4 / τ)
  field_simp

/-- The root-finding loss of the maximizer of the IPO objective is $0$. The example assumes
nothing; the positivity of the reference policy is proved. -/
example (τ : ℝ) :
    rootFindingLoss pref u u τ ()
      (KLRegularizedReward.optimalPolicy (totalPreference pref u) u τ ()) = 0 :=
  rootFindingLoss_optimalPolicy pref u u τ () fun y _ ↦ by simp [u]

end CSLibExtTest.MachineLearning.IdentityPreferenceOptimization
