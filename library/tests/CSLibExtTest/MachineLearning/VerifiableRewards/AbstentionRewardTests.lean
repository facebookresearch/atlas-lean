/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.AbstentionReward

/-!
# Tests for the abstention reward

One answer, right with probability `1/4`, and the abstention, each with reference probability `1/2`.
The penalty is `β = 1 / (4 log 2)`, so that `e^{(1/4)/β} = 2`.

* With 0/1 grading the trained policy abstains with probability `1/3`, less than `1/2`.
* With the penalty `1` for a wrong answer (threshold `1/2`) it abstains with probability `4/5`,
  more than `1/2`.
* As the penalty on the relative entropy vanishes, the abstention tends to `0` with 0/1 grading and
  to `1` with the penalty `1`; it is a nondecreasing function of the penalty for wrong answers.
-/

open Finset Real Filter Topology
open Cslib.MachineLearning.VerifiableRewards.AbstentionReward

namespace CSLibExtTest.MachineLearning.VerifiableRewards.AbstentionReward

/-- The uniform reference law on the answer and the abstention. -/
noncomputable def ref : PMF (Option Unit) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_option, Fintype.sum_unique]
    exact ENNReal.inv_two_add_inv_two)

/-- The probability that the answer is right. -/
noncomputable def chance : Unit → ℝ := fun _ => 1 / 4

/-- The penalty on the relative entropy. -/
noncomputable def penalty : ℝ := 1 / (4 * Real.log 2)

/-- The reference probabilities are `1/2`. -/
theorem ref_toReal (o : Option Unit) : (ref o).toReal = 1 / 2 := by
  simp [ref]

/-- The penalty is positive. -/
theorem penalty_pos : 0 < penalty := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold penalty
  positivity

/-- **0/1 grading: the trained policy abstains with probability `1/3`.** -/
theorem abstain_zero_one : (trained ref chance 0 penalty none).toReal = 1 / 3 := by
  rw [trained_none, Fintype.sum_unique, ref_toReal, ref_toReal]
  have he : exp ((chance default - 0 * (1 - chance default)) / penalty) = 2 := by
    rw [show (chance default - 0 * (1 - chance default)) / penalty = Real.log 2 by
      simp only [chance, penalty]
      field_simp
      ring]
    exact exp_log (by norm_num)
  rw [he]
  norm_num

/-- **0/1 grading abstains strictly less than the reference.** -/
theorem abstain_zero_one_lt : (trained ref chance 0 penalty none).toReal < (ref none).toReal := by
  obtain ⟨hle, hiff⟩ := zero_one_grading (π₀ := ref) (q := chance) penalty_pos.le
    (fun _ _ => by norm_num [chance])
  refine lt_of_le_of_ne hle fun heq => ?_
  have h := (hiff penalty_pos (by simp [ref])).1 heq () (by simp [ref])
  norm_num [chance] at h

/-- **With the penalty `1` the trained policy abstains with probability `4/5`.** -/
theorem abstain_penalty : (trained ref chance 1 penalty none).toReal = 4 / 5 := by
  rw [trained_none, Fintype.sum_unique, ref_toReal, ref_toReal]
  have he : exp ((chance default - 1 * (1 - chance default)) / penalty) = 1 / 4 := by
    rw [show (chance default - 1 * (1 - chance default)) / penalty = -(2 * Real.log 2) by
      simp only [chance, penalty]
      field_simp
      ring, exp_neg, ← Real.log_rpow (by norm_num), exp_log (by positivity)]
    norm_num
  rw [he]
  norm_num

/-- **With the penalty `1` the trained policy abstains at least as often as the reference**,
since the chance `1/4` is below the threshold `1/2`. -/
theorem abstain_penalty_ge : (ref none).toReal ≤ (trained ref chance 1 penalty none).toReal :=
  (penalty_grading (π₀ := ref) (q := chance) penalty_pos.le (by norm_num)).1
    (fun _ _ => by norm_num [chance])

/-- **The abstention is nondecreasing in the penalty for wrong answers.** -/
theorem abstain_monotone : Monotone fun c => (trained ref chance c penalty none).toReal :=
  monotone_penalty penalty_pos.le fun _ _ => by norm_num [chance]

/-- **0/1 grading: the abstention tends to `0` as the penalty vanishes.** -/
theorem abstain_zero_one_limit :
    Tendsto (fun β => (trained ref chance 0 β none).toReal) (𝓝[>] 0) (𝓝 0) :=
  abstain_tendsto_zero (by norm_num) (y₀ := ()) (by simp [ref]) (by norm_num [chance])

/-- **With the penalty `1` the abstention tends to `1` as the penalty vanishes.** -/
theorem abstain_penalty_limit :
    Tendsto (fun β => (trained ref chance 1 β none).toReal) (𝓝[>] 0) (𝓝 1) :=
  abstain_tendsto_one (by norm_num) (by simp [ref]) fun _ _ => by norm_num [chance]

end CSLibExtTest.MachineLearning.VerifiableRewards.AbstentionReward
