/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import all CSLibExtTest.MachineLearning.Bandit.CanonicalModelBernoulliTests
import all CSLibExtTest.MachineLearning.Bandit.RewardStackTests

/-!
# Deterministic policy tests

The policy that always pulls arm `0`: on every stacks its run pulls arm `0` in every round and
reads the rewards of arm `0`'s stack in order, its reward-stack law is the image of the law of the
stacks under the run, and its expected pull count of arm `0` under the canonical law is the
horizon.

Rewards read off a history: on a concrete two-armed history of three rounds, the rewards of each
arm in order, and `0` for a missing one. Win-stay, lose-shift (`CanonicalModelBernoulliTests`)
on stacks: its arm in round `2` is arm `0` exactly when the first entry of arm `0`'s stack is `1`,
and otherwise the first reward of arm `1` is the first entry of arm `1`'s stack. On the two-armed
Bernoulli bandit with success probabilities `p 0` and `p 1`, under the policy that always pulls
arm `0`: each reward of arm `0` read off the history, and the mean of its first two rewards, have
expectation `p 0`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.DeterministicPolicy

open MeasureTheory ProbabilityTheory Finset Cslib.MachineLearning.Bandit
open CSLibExtTest.MachineLearning.Bandit.Bernoulli CSLibExtTest.MachineLearning.Bandit.RewardStack

variable {k : ℕ} [NeZero k] (ν : StochasticBandit k)

/-- The choice of arm `0` after every history. -/
def always (t : ℕ) (_ : History k t) : Fin k := 0

theorem measurable_always (t : ℕ) : Measurable (always (k := k) t) := measurable_const

/-- The policy that always pulls arm `0`. -/
noncomputable def alwaysPolicy : Policy k where
  kernel t := Kernel.deterministic (always t) (measurable_always t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_always t)

/-- The run pulls arm `0` in every round. -/
theorem pullCount_detRun_always (x : ℕ → Fin k → ℝ) :
    ∀ n, pullCount 0 (detRun always x n) = n
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc, pullCount_detRun_always x n]
    simp [always]

/-- Its reward in round `n + 1` is the entry `n` of arm `0`'s stack. -/
example (x : ℕ → Fin k → ℝ) (n : ℕ) :
    (detRun always x (n + 1) (Fin.last n)).2 = x n 0 := by
  rw [detRun_succ, Fin.snoc_last]
  simp only [always, pullCount_detRun_always]

/-- The reward-stack law is the image of the law of the stacks under the run. -/
example (n : ℕ) : rewardStackLaw ν alwaysPolicy n =
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map fun x ↦ (x, detRun always x n) :=
  rewardStackLaw_eq_map_detRun ν alwaysPolicy measurable_always (fun _ ↦ rfl) n

/-- The expected pull count of arm `0` under the canonical law is the horizon. -/
example (n : ℕ) : ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw ν alwaysPolicy n = n := by
  rw [integral_canonicalLaw_eq_integral_detRun ν alwaysPolicy measurable_always (fun _ ↦ rfl) n
    (g := fun h ↦ (pullCount 0 h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount 0))]
  simp [pullCount_detRun_always]

/-! ## Rewards read off a concrete history -/

omit [NeZero k] in
/-- A history of no rounds has no reward. -/
theorem nthReward_zero (i : Fin k) (h : History k 0) (m : ℕ) : nthReward i h m = 0 := by
  simp [nthReward]

omit [NeZero k] in
/-- No arm is played in a history of no rounds. -/
theorem pullCount_zero (i : Fin k) (h : History k 0) : pullCount i h = 0 := by
  simp [pullCount]

omit [NeZero k] in
/-- The only round of a history of one round is its last one. -/
theorem snoc_apply_zero (h : History k 0) (p : Fin k × ℝ) :
    (Fin.snoc h p : History k 1) 0 = p := by
  simp [Fin.snoc]

/-- A two-armed history of three rounds: arm `0` pays `5`, then arm `1` pays `7`, then arm `0`
pays `2`. -/
noncomputable def hist3 : History 2 3 :=
  Fin.snoc (Fin.snoc (Fin.snoc (default : History 2 0) (0, 5)) (1, 7)) (0, 2)

/-- In `hist3`, the first two rewards of arm `0` are `5` and `2`, it has no third reward, which
reads as `0`, and the first reward of arm `1` is `7`. -/
example : nthReward 0 hist3 0 = 5 ∧ nthReward 0 hist3 1 = 2 ∧ nthReward 0 hist3 2 = 0 ∧
    nthReward 1 hist3 0 = 7 := by
  simp only [hist3, nthReward_snoc, pullCount_snoc, nthReward_zero, pullCount_zero]
  norm_num

/-! ## Win-stay, lose-shift on stacks -/

/-- Under win-stay, lose-shift, the arm of round `2` is arm `0` if the first entry of arm `0`'s
stack is `1`, and arm `1` otherwise. -/
example (x : ℕ → Fin 2 → ℝ) :
    (detRun wslsArm x 2 1).1 = if x 0 0 = 1 then 0 else 1 := by
  rw [detRun_apply_fst wslsArm x 2 1]
  simp [wslsArm, detRun, pullCount_zero, snoc_apply_zero]

/-- Under win-stay, lose-shift, if the first entry of arm `0`'s stack is not `1`, arm `1` is
played in round `2`, and the first reward of arm `1` read off the history of two rounds is the
first entry of arm `1`'s stack. -/
example (x : ℕ → Fin 2 → ℝ) (hx : x 0 0 ≠ 1) : nthReward 1 (detRun wslsArm x 2) 0 = x 0 1 := by
  have h : pullCount 1 (detRun wslsArm x 2) = 1 := by
    simp [detRun, pullCount_snoc, wslsArm, hx, pullCount_zero, snoc_apply_zero]
  rw [nthReward_detRun, h]
  simp

/-! ## Expectations on a Bernoulli bandit -/

/-- On the two-armed Bernoulli bandit with success probabilities `p 0` and `p 1`, under the policy
that always pulls arm `0`, the `(m + 1)`-th reward of arm `0` read off the history of `n > m`
rounds has expectation `p 0`. -/
example (p : Fin 2 → unitInterval) {m n : ℕ} (hmn : m < n) :
    ∫ h, nthReward 0 h m ∂canonicalLaw (bernoulliBandit p) alwaysPolicy n = p 0 := by
  rw [integral_canonicalLaw_eq_integral_detRun _ alwaysPolicy measurable_always (fun _ ↦ rfl) n
    (measurable_nthReward 0 m)]
  have hrun : ∀ x : ℕ → Fin 2 → ℝ, nthReward 0 (detRun always x n) m = x m 0 := fun x ↦ by
    rw [nthReward_detRun, pullCount_detRun_always]
    simp [hmn]
  simp_rw [hrun]
  rw [integral_stack_apply, mean_bernoulliBandit]

/-- On the two-armed Bernoulli bandit with success probabilities `p 0` and `p 1`, under the policy
that always pulls arm `0`, the mean of the first two rewards of arm `0` read off the history of
`n ≥ 2` rounds has expectation `p 0`. -/
example (p : Fin 2 → unitInterval) {n : ℕ} (hn : 2 ≤ n) :
    ∫ h, histMean h 2 0 ∂canonicalLaw (bernoulliBandit p) alwaysPolicy n = p 0 := by
  rw [integral_canonicalLaw_eq_integral_detRun _ alwaysPolicy measurable_always (fun _ ↦ rfl) n
    (measurable_histMean 2 0)]
  have hrun : ∀ x : ℕ → Fin 2 → ℝ, histMean (detRun always x n) 2 0 = (x 0 0 + x 1 0) / 2 :=
    fun x ↦ by
      rw [histMean_detRun (s := 2) always x (by rw [pullCount_detRun_always]; exact hn)]
      simp [sum_range_succ]
  simp_rw [hrun]
  rw [integral_div, integral_add (integrable_stack_bernoulliBandit p 0 0)
    (integrable_stack_bernoulliBandit p 1 0), integral_stack_apply, integral_stack_apply,
    mean_bernoulliBandit]
  ring

/-- Under the policy that always pulls arm `0`, the mean of the first two rewards of arm `0` read
off the history of three rounds is the mean of the first two entries of arm `0`'s stack. -/
example (x : ℕ → Fin k → ℝ) : histMean (detRun always x 3) 2 0 = (x 0 0 + x 1 0) / 2 := by
  rw [histMean_detRun (s := 2) always x (by rw [pullCount_detRun_always]; norm_num)]
  simp [sum_range_succ]

end CSLibExtTest.MachineLearning.Bandit.DeterministicPolicy
