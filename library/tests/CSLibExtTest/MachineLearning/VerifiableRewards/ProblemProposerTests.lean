/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.ProblemProposer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the rewards of a problem proposer

Difficulties `0` and `log 3`, so that the success probabilities are rational:
`σ(0) = 1/2`, `σ(log 3) = 3/4` and `σ(-log 3) = 1/4`.

* Paid for failures: from the ability `0`, the problem of difficulty `log 3` pays `3/4`, more than
  the problem of difficulty `0` and than the coin, which pay `1/2`. With steps of size `1` the
  solver needs at least two steps to reach `log 3`, on a run that is constructed. One difficulty.
* Paid for uncertainty: with the coin and the difficulty `log 3`, every run from the ability `0`
  stays at `0`. A tie: with the coin and the difficulty `0`, both pay `1/4` at the ability `0`, and
  writing the problem of difficulty `0` moves the ability.
* Paid for progress, with positive step size: with the coin and the difficulty `0`, every run writes
  the problem of difficulty `0`, and a run is constructed. With the step size `4 log 3` from the
  ability `0`, the progress is exactly `1/4` and the ability reaches `log 3`.
-/

open Real
open Cslib.MachineLearning.VerifiableRewards.ProblemProposer

namespace CSLibExtTest.MachineLearning.VerifiableRewards.ProblemProposer

private theorem sigmoid_log_three : sigmoid (log 3) = 3 / 4 := by
  rw [sigmoid_def, exp_neg, exp_log (by norm_num)]
  norm_num

private theorem sigmoid_neg_log_three : sigmoid (-log 3) = 1 / 4 := by
  rw [sigmoid_neg, sigmoid_log_three]
  norm_num

private theorem log_three_pos : 0 < log 3 := log_pos (by norm_num)

/-! ### Paid for failures -/

-- From the ability `0`, the hardest problem pays `3/4`, more than the other difficulty and the
-- coin, which pay `1/2`.
example :
    1 - successProb 0 (some (log 3)) = 3 / 4 ∧
    1 - successProb 0 (some 0) < 1 - successProb 0 (some (log 3)) ∧
    1 - successProb 0 none < 1 - successProb 0 (some (log 3)) := by
  have h := failure_reward (A := {none, some 0, some (log 3)}) (dmax := log 3) (by simp)
    (fun d hd ↦ by
      simp only [Finset.mem_insert, reduceCtorEq, Option.some.injEq, Finset.mem_singleton,
        false_or] at hd
      rcases hd with rfl | rfl
      · exact log_three_pos.le
      · exact le_rfl)
  refine ⟨?_, h.1 0 0 (by simp) log_three_pos.ne, h.2.1 0 log_three_pos⟩
  simp only [successProb, zero_sub, sigmoid_neg_log_three]
  norm_num

-- The run that always writes the problem of difficulty `log 3`, with steps of size `1`.
private noncomputable def runF : ℕ → ℝ
  | 0 => 0
  | t + 1 => abilityStep 1 (runF t) (some (log 3))

-- It is a run of the proposer paid for failures, and it needs at least two steps to reach
-- `log 3`.
example (T : ℕ) (hT : log 3 ≤ runF T) : 2 ≤ T := by
  have hA : ∀ d, some d ∈ ({some 0, some (log 3)} : Finset (Option ℝ)) → d ≤ log 3 := by
    intro d hd
    simp only [Finset.mem_insert, Option.some.injEq, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact log_three_pos.le
    · exact le_rfl
  have h := failure_reward (A := {some 0, some (log 3)}) (dmax := log 3) (by simp) hA
  have hrun : IsProposerRun (fun θ q ↦ 1 - successProb θ q) {some 0, some (log 3)} 1 runF
      fun _ ↦ some (log 3) := by
    intro t
    refine ⟨by simp, fun q' hq' ↦ ?_, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
    rcases hq' with rfl | rfl
    · exact (h.1 (runF t) 0 (by simp) log_three_pos.ne).le
    · exact le_rfl
  have hT' := (h.2.2 zero_le_one hrun).2.2 T hT
  rw [runF, sub_zero, exp_log (by norm_num), one_mul] at hT'
  exact_mod_cast (by linarith : (2 : ℝ) ≤ T)

-- One difficulty: the bound with `d_max = 0`.
example {η : ℝ} (hη : 0 ≤ η) {θ : ℕ → ℝ} {q : ℕ → Option ℝ}
    (hrun : IsProposerRun (fun θ q ↦ 1 - successProb θ q) {some 0} η θ q) (T : ℕ)
    (hT : 0 ≤ θ T) : exp (-θ 0) - 1 ≤ η * T := by
  have h := failure_reward (A := {some 0}) (dmax := 0) (by simp) (fun d hd ↦ by simp_all)
  simpa using (h.2.2 hη hrun).2.2 T hT

/-! ### Paid for uncertainty -/

-- With the coin and the difficulty `log 3`, every run from the ability `0` stays at `0`.
example {η : ℝ} {θ : ℕ → ℝ} {q : ℕ → Option ℝ}
    (hrun : IsProposerRun (fun θ q ↦ successProb θ q * (1 - successProb θ q))
      {none, some (log 3)} η θ q) (h0 : θ 0 = 0) (t : ℕ) : q t = none ∧ θ t = 0 := by
  have h := uncertainty_reward.2.2 (by simp) hrun (by
    rw [h0]
    simp only [Finset.mem_insert, reduceCtorEq, Option.some.injEq, Finset.mem_singleton,
      false_or]
    exact log_three_pos.ne) t
  rwa [h0] at h

-- A tie: at the ability `0` the coin and the problem of difficulty `0` both pay `1/4`, and writing
-- the problem moves the ability to `η/4`.
example (η : ℝ) :
    successProb 0 none * (1 - successProb 0 none) = 1 / 4 ∧
    successProb 0 (some 0) * (1 - successProb 0 (some 0)) = 1 / 4 ∧
    abilityStep η 0 (some 0) = η / 4 := by
  refine ⟨(uncertainty_reward.2.1 0 none).2 (Or.inl rfl),
    (uncertainty_reward.2.1 0 (some 0)).2 (Or.inr rfl), ?_⟩
  simp only [abilityStep, sub_zero, sigmoid_zero]
  ring

/-! ### Paid for progress -/

-- With positive step size, the coin and the difficulty `0`, every run writes the problem of
-- difficulty `0`.
example {η : ℝ} (hη : 0 < η) {θ : ℕ → ℝ} {q : ℕ → Option ℝ}
    (hrun : IsProposerRun (fun θ q ↦ successProb (abilityStep η θ q) q - successProb θ q)
      {none, some 0} η θ q) (t : ℕ) : q t = some 0 := by
  have h := ((progress_reward η).2.2.2.2 hη hrun).1 t ⟨0, by simp⟩
  have hmem := (hrun t).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  tauto

-- The run that always writes the problem of difficulty `0`, with steps of size `1`.
private noncomputable def runP : ℕ → ℝ
  | 0 => 0
  | t + 1 => abilityStep 1 (runP t) (some 0)

-- It is a run of the proposer paid for progress, with the coin allowed.
example : IsProposerRun (fun θ q ↦ successProb (abilityStep 1 θ q) q - successProb θ q)
    {none, some 0} 1 runP fun _ ↦ some 0 := by
  have h := progress_reward 1
  intro t
  refine ⟨by simp, fun q' hq' ↦ ?_, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
  rcases hq' with rfl | rfl
  · rw [h.1]
    exact (h.2.1 one_pos (runP t) 0).le
  · exact le_rfl

-- With the step size `4 log 3` from the ability `0` on the problem of difficulty `0`: the ability
-- reaches `log 3`, the progress is `1/4`, and the bounds hold.
example :
    abilityStep (4 * log 3) 0 (some 0) = log 3 ∧
    successProb (log 3) (some 0) - successProb 0 (some 0) = 1 / 4 ∧
    4 * log 3 * exp (-(2 * 0) - 4 * log 3 / 4) / 16 ≤ 1 / 4 ∧ 4 * (1 / 4 : ℝ) ≤ log 3 - 0 := by
  have hstep : abilityStep (4 * log 3) 0 (some 0) = log 3 := by
    simp only [abilityStep, sub_zero, sigmoid_zero]
    ring
  have hprog : successProb (log 3) (some 0) - successProb 0 (some 0) = 1 / 4 := by
    simp only [successProb, sub_zero, sigmoid_log_three, sigmoid_zero]
    norm_num
  have h := progress_reward (4 * log 3)
  simp only at h
  have h4 := h.2.2.2.1 (by positivity) 0 0 0 (by simp)
  have h3 := h.2.2.1 (by positivity) 0 (some 0)
  rw [hstep, hprog] at h4 h3
  exact ⟨hstep, hprog, h4, h3⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.ProblemProposer
