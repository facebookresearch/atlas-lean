/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.UCB.RegretBound
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# UCB(δ) tests

* The index of an arm not yet played is `+∞`, so after the empty history all the arms tie and
  UCB(δ) plays arm `0`, the least one; its first kernel is the point mass at arm `0`.
* After one round in which arm `0` is played with reward `r`, the index of arm `0` is
  `r + √(2 log (1/δ))`, and UCB(δ) plays arm `1` if there are at least two arms.
* The hypotheses of the regret bounds are satisfiable: Gaussian rewards with variance `1` are
  `1`-subgaussian. For two Gaussian arms with means `1` and `0`, the regret of UCB(δ) with
  `δ = 1/n²` is at most `3 + 16 log n`, and at most `8 √(2 n log n) + 3`.
-/

namespace CSLibExtTest.MachineLearning.UCB

open MeasureTheory ProbabilityTheory Finset Real
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCB

/-! ## The index and the arm -/

section Index

variable {k : ℕ}

/-- The index of an arm not yet played is `+∞`. -/
example (δ : ℝ) (i : Fin k) : ucbIndex δ (default : History k 0) i = ⊤ := by
  simp [ucbIndex, pullCount]

/-- After the empty history all the arms have index `+∞`, and UCB(δ) plays the least arm. -/
theorem ucbArm_default [NeZero k] (δ : ℝ) : ucbArm δ (default : History k 0) = 0 := by
  have h : (List.finRange k).argmax (ucbIndex δ (default : History k 0)) = some 0 := by
    refine List.argmax_eq_some_iff.2 ⟨List.mem_finRange 0, fun a _ ↦ ?_, fun a _ _ ↦ ?_⟩
    · simp [ucbIndex, pullCount]
    · rw [List.idxOf_finRange, List.idxOf_finRange, Fin.val_zero]
      exact Nat.zero_le _
  rw [ucbArm_eq, h, Option.getD_some]

/-- The first kernel of the policy UCB(δ) is the point mass at arm `0`. -/
example [NeZero k] (δ : ℝ) : (ucb (k := k) δ).kernel 0 default = Measure.dirac 0 := by
  rw [ucb_kernel, Kernel.deterministic_apply, ucbArm_default]

/-- The history of one round in which arm `0` is played with reward `r`. -/
def oneRound [NeZero k] (r : ℝ) : History k 1 := fun _ ↦ (0, r)

/-- After that round, the index of arm `0` is `r + √(2 log (1/δ))`. -/
example [NeZero k] (δ r : ℝ) :
    ucbIndex δ (oneRound (k := k) r) 0 =
      ((r + √(2 * log (1 / δ)) : ℝ) : EReal) := by
  have hc : pullCount 0 (oneRound (k := k) r) = 1 := by simp [pullCount, oneRound]
  simp [ucbIndex, hc, rewardSum, oneRound, bonus]

/-- With two arms, after that round UCB(δ) plays arm `1`, whose index is `+∞`. -/
example (δ r : ℝ) : ucbArm δ (oneRound (k := 2) r) = 1 := by
  have hc : pullCount 1 (oneRound (k := 2) r) = 0 := by simp [pullCount, oneRound]
  have hc0 : pullCount 0 (oneRound (k := 2) r) = 1 := by simp [pullCount, oneRound]
  have h : (List.finRange 2).argmax (ucbIndex δ (oneRound (k := 2) r)) = some 1 := by
    refine List.argmax_eq_some_iff.2 ⟨List.mem_finRange 1, fun a _ ↦ ?_, fun a _ ha ↦ ?_⟩
    · simp [ucbIndex, hc]
    · fin_cases a
      · simp [ucbIndex, hc, hc0] at ha
      · exact le_rfl
  rw [ucbArm_eq, h, Option.getD_some]

end Index

/-! ## Gaussian arms -/

section Gaussian

variable {k : ℕ}

/-- Gaussian rewards with variance `1` are `1`-subgaussian. -/
theorem hasSubgaussianMGF_gaussianReal_sub (μ : ℝ) :
    HasSubgaussianMGF (fun x ↦ x - μ) 1 (gaussianReal μ 1) := by
  rw [← HasSubgaussianMGF.id_map_iff (X := fun x : ℝ ↦ x - μ) (by fun_prop),
    gaussianReal_map_sub_const, sub_self]
  refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
  rw [mgf_id_gaussianReal]
  simp

/-- The bandit whose arm `i` has Gaussian rewards with mean `μ i` and variance `1`. -/
noncomputable def gaussianBandit (μ : Fin k → ℝ) : StochasticBandit k :=
  ⟨fun i ↦ gaussianReal (μ i) 1, fun _ ↦ inferInstance⟩

theorem mean_gaussianBandit (μ : Fin k → ℝ) (i : Fin k) : (gaussianBandit μ).mean i = μ i :=
  integral_id_gaussianReal

theorem hasSubgaussianMGF_gaussianBandit (μ : Fin k → ℝ) (i : Fin k) :
    HasSubgaussianMGF (fun x ↦ x - (gaussianBandit μ).mean i) 1 ((gaussianBandit μ).law i) := by
  rw [mean_gaussianBandit]
  exact hasSubgaussianMGF_gaussianReal_sub (μ i)

/-- The two Gaussian arms with means `1` and `0`. -/
noncomputable abbrev twoArms : StochasticBandit 2 := gaussianBandit ![1, 0]

theorem maxMean_twoArms : twoArms.maxMean = 1 := by
  refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [mean_gaussianBandit]
  · simpa [mean_gaussianBandit] using twoArms.mean_le_maxMean 0

/-- For two Gaussian arms with means `1` and `0`, the regret of UCB(δ) with `δ = 1/n²` over `n`
rounds is at most `3 + 16 log n`. -/
example (n : ℕ) : regret twoArms (ucb (1 / (n : ℝ) ^ 2)) n ≤ 3 + 16 * log n := by
  refine (regret_ucb_le (hasSubgaussianMGF_gaussianBandit ![1, 0]) n).trans (le_of_eq ?_)
  simp only [maxMean_twoArms, mean_gaussianBandit, sum_filter, Fin.sum_univ_two]
  norm_num

/-- For the same arms, the gap-free bound gives at most `8 √(2 n log n) + 3`. -/
example (n : ℕ) :
    regret twoArms (ucb (1 / (n : ℝ) ^ 2)) n ≤ 8 * √(n * 2 * log n) + 3 := by
  refine (regret_ucb_le_sqrt (hasSubgaussianMGF_gaussianBandit ![1, 0]) n).trans (le_of_eq ?_)
  simp only [maxMean_twoArms, mean_gaussianBandit, Fin.sum_univ_two]
  norm_num

end Gaussian

end CSLibExtTest.MachineLearning.UCB
