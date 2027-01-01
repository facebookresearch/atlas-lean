/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.OppositeMeans

/-!
# Tests for two arms with opposite means

* The rule of the upper bound is a policy: its kernels are point masses at a measurable choice of
  arm, and on the history `((0, 3/2), (1, 2))` the signed sum is `3/2 - 2 < 0`, so it plays arm
  `1`.
* Gaussian rewards `N(θ, 1)` and `N(-θ, 1)` satisfy the sub-Gaussian hypothesis, so for `θ = 1`
  the regret of the rule is at most `6` for every horizon.
* For `θ = 1` the lower bound gives `(1 - exp (-2n)) / 4` for every policy and every horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace CSLibExtTest.MachineLearning.Bandit.OppositeMeans

open Cslib.MachineLearning.Bandit

/-- The arm chosen by the rule: `0` if the signed sum is nonnegative, `1` otherwise. -/
noncomputable def choice (t : ℕ) (h : History 2 t) : Fin 2 :=
  if 0 ≤ ∑ s, (if (h s).1 = 0 then (h s).2 else -(h s).2) then 0 else 1

theorem measurable_choice (t : ℕ) : Measurable (choice t) := by
  refine Measurable.ite (measurableSet_le measurable_const ?_) measurable_const measurable_const
  refine Finset.measurable_sum _ fun s _ => ?_
  exact Measurable.ite ((measurable_pi_apply s).fst (measurableSet_singleton 0))
    (measurable_pi_apply s).snd (measurable_pi_apply s).snd.neg

/-- The rule as a policy. -/
noncomputable def signRule : Policy 2 where
  kernel t := Kernel.deterministic (choice t) (measurable_choice t)
  isMarkovKernel_kernel _ := inferInstance

theorem signRule_kernel (t : ℕ) (h : History 2 t) :
    signRule.kernel t h =
      Measure.dirac (if 0 ≤ ∑ s, (if (h s).1 = 0 then (h s).2 else -(h s).2) then 0 else 1) :=
  Kernel.deterministic_apply (measurable_choice t) h

/-- On the history `((0, 3/2), (1, 2))`, the signed sum is `-1/2`, and the rule plays arm `1`. -/
example : signRule.kernel 2 ![((0 : Fin 2), (3 / 2 : ℝ)), (1, 2)] = Measure.dirac 1 := by
  rw [signRule_kernel]
  congr 1
  norm_num [Fin.sum_univ_two]

/-- Unit-variance Gaussian rewards are sub-Gaussian with variance factor `1` around their mean. -/
theorem hasSubgaussianMGF_gaussianReal (m : ℝ) :
    HasSubgaussianMGF (fun x => x - m) 1 (gaussianReal m 1) := by
  rw [← HasSubgaussianMGF.id_map_iff (by fun_prop)]
  have e : (gaussianReal m 1).map (fun x => x - m) = gaussianReal 0 1 := by
    rw [gaussianReal_map_sub_const, sub_self]
  rw [e]
  exact ⟨fun t => by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t,
    fun t => by rw [mgf_id_gaussianReal]; simp⟩

/-- For `θ = 1` and Gaussian rewards, the regret of the rule is at most `6` for every horizon. -/
example (ν : StochasticBandit 2) (hν : ν.law 0 = gaussianReal 1 1 ∧ ν.law 1 = gaussianReal (-1) 1)
    (n : ℕ) : regret ν signRule n ≤ 6 := by
  have h0 : HasSubgaussianMGF (fun x => x - 1) 1 (ν.law 0) := by
    rw [hν.1]; exact hasSubgaussianMGF_gaussianReal 1
  have h1 : HasSubgaussianMGF (fun x => x + 1) 1 (ν.law 1) := by
    rw [hν.2]
    simpa using hasSubgaussianMGF_gaussianReal (-1)
  obtain ⟨hle, hsum⟩ := oppositeMeans_regret_le ν signRule 1 h0 h1 signRule_kernel n
  have : (2 : ℝ) * |1| + 4 / |1| = 6 := by norm_num
  linarith

/-- For `θ = 1`, every policy has regret at least `(1 - exp (-2n)) / 4` on one of the two
bandits. -/
example (π : Policy 2) (ν ν' : StochasticBandit 2)
    (hν : ν.law 0 = gaussianReal 1 1 ∧ ν.law 1 = gaussianReal (-1) 1)
    (hν' : ν'.law 0 = gaussianReal (-1) 1 ∧ ν'.law 1 = gaussianReal 1 1) (n : ℕ) :
    (1 - Real.exp (-(2 * n))) / 4 ≤ max (regret ν π n) (regret ν' π n) := by
  obtain ⟨h1, h2⟩ := oppositeMeans_regret_ge π 1 ν ν' hν hν' n
  have e : (1 - Real.exp (-(2 * n * (1 : ℝ) ^ 2))) / (4 * |(1 : ℝ)|) =
      (1 - Real.exp (-(2 * n))) / 4 := by norm_num
  linarith

end CSLibExtTest.MachineLearning.Bandit.OppositeMeans
