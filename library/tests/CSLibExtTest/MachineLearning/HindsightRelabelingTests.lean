/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.HindsightRelabeling

/-!
# Imitating relabeled attempts: tests

* Two actions and two goals with noise `1/4` and uniform initial data: at every round the relabeled
  policy plays the best action with probability `3/4` and succeeds with probability `5/8`, against
  `3/4` for always playing the best action.
* Uniform data and success probabilities `1/2` and `1/4` at a goal: the relabeled policy succeeds
  with probability `5/12`, more than `3/8`, and at most `1/2`.
* Outcomes without noise and a goal reached by the data with positive probability: the relabeled
  policy succeeds with probability `1`.
-/

public section

namespace CSLibExtTest.MachineLearning.HindsightRelabelingTests

open MathlibExt.Probability.FiniteProbability Cslib.MachineLearning.HindsightRelabeling

-- Two actions and two goals with noise `1/4` and uniform initial data: the relabeled policy plays
-- the best action with probability `3/4` and succeeds with probability `5/8` at every round,
-- less than `3/4`.
example (t : ℕ) (j : Fin 2) :
    relabeledPolicy (relabelRounds (noisyOutcome 2 (1 / 4)) (fun _ ↦ 1 / 2) t)
        (noisyOutcome 2 (1 / 4)) j j = 3 / 4 ∧
      expectation (relabeledPolicy (relabelRounds (noisyOutcome 2 (1 / 4)) (fun _ ↦ 1 / 2) t)
        (noisyOutcome 2 (1 / 4)) j) (fun i ↦ noisyOutcome 2 (1 / 4) i j) = 5 / 8 ∧
      (5 / 8 : ℝ) < 3 / 4 := by
  obtain ⟨-, hpol, hsucc, -⟩ := relabelRounds_noisy (n := 2) le_rfl (1 / 4) t
  push_cast at hpol hsucc
  refine ⟨?_, ?_, by norm_num⟩
  · rw [hpol]
    norm_num [noisyOutcome]
  · rw [hsucc]
    norm_num

/-- Two actions with success probabilities `1/2` and `1/4` at a single goal. -/
noncomputable def halfQuarter : Fin 2 → Unit → ℝ := fun a _ ↦ ![1 / 2, 1 / 4] a

-- Uniform data: the relabeled policy succeeds with probability `5/12`, more than the `3/8` of the
-- data.
example : expectation (relabeledPolicy (fun _ ↦ 1 / 2) halfQuarter ()) (fun a ↦ halfQuarter a ()) =
    5 / 12 ∧ expectation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun a ↦ halfQuarter a ()) = 3 / 8 := by
  have hE : expectation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun a ↦ halfQuarter a ()) = 3 / 8 := by
    norm_num [expectation, halfQuarter, Fin.sum_univ_two]
  have h := (success_relabeledPolicy (fun _ ↦ 1 / 2) halfQuarter (fun _ ↦ by norm_num)
    (by norm_num [Fin.sum_univ_two]) () (by rw [hE]; norm_num)).1
  refine ⟨?_, hE⟩
  rw [h, hE]
  norm_num [variance, expectation, halfQuarter, Fin.sum_univ_two]

-- Uniform data: the relabeled policy succeeds at most as often as the best action, `1/2`, and
-- strictly less since the second action can reach the goal.
example : expectation (relabeledPolicy (fun _ ↦ 1 / 2) halfQuarter ()) (fun a ↦ halfQuarter a ()) <
    1 / 2 := by
  have hE : expectation (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun a ↦ halfQuarter a ()) = 3 / 8 := by
    norm_num [expectation, halfQuarter, Fin.sum_univ_two]
  obtain ⟨hle, heq⟩ := success_relabeledPolicy_le (fun _ ↦ 1 / 2) halfQuarter
    (fun _ ↦ by norm_num) () (fun a ↦ by fin_cases a <;> norm_num [halfQuarter])
    (by rw [hE]; norm_num) (1 / 2) (fun a _ ↦ by fin_cases a <;> norm_num [halfQuarter])
  refine lt_of_le_of_ne hle fun h ↦ ?_
  have := heq.1 h 1 (by norm_num [halfQuarter])
  norm_num [halfQuarter] at this

/-- Two actions, the first reaching the goal surely and the second never. -/
noncomputable def sure : Fin 2 → Unit → ℝ := fun a _ ↦ ![1, 0] a

-- Without noise: from data that play the first action with probability `1/3`, the relabeled
-- policy succeeds with probability `1`.
example : expectation (relabeledPolicy ![1 / 3, 2 / 3] sure ()) (fun a ↦ sure a ()) = 1 :=
  success_relabeledPolicy_eq_one ![1 / 3, 2 / 3] sure ()
    (fun a ↦ by fin_cases a <;> simp [sure])
    (by norm_num [expectation, sure, Fin.sum_univ_two])

end CSLibExtTest.MachineLearning.HindsightRelabelingTests
