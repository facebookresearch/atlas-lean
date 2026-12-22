/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionTimes

/-! Tests for absorption times of finite Markov chains, on the chain on `{0, 1, 2}` that from `1`
jumps to `0` or to `2` with probability `1/2` each and stays put at `0` and `2`: absorbing states,
the mean absorption time and the mean conditional absorption time from `1` (both `1`), the
absorption probability, and the reversal of the states. -/

open Filter Finset
open scoped Topology

namespace MathlibExtTest.Probability.MarkovChain.AbsorptionTimes

/-- The transition probabilities of the chain. -/
noncomputable def jumpProb : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1 / 2, 0, 1 / 2], ![0, 0, 1]]

/-- The chain as a stochastic matrix. -/
noncomputable def jump : StochasticMatrix 2 where
  prob := jumpProb
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> norm_num [jumpProb]
  row_sum i := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    fin_cases i <;> norm_num [jumpProb]

theorem jump_isAbsorbing_zero : jump.IsAbsorbing 0 := fun j => by
  fin_cases j <;> norm_num [jump, jumpProb]

theorem jump_isAbsorbing_two : jump.IsAbsorbing 2 := fun j => by
  fin_cases j <;> norm_num [jump, jumpProb]

/-- One step from `1` reaches `0` or `2` with probability `1/2` each. -/
theorem jump_matPow_succ_one (t : ℕ) (j : Fin 3) :
    jump.matPow (t + 1) 1 j = (if j = 0 then 1 / 2 else 0) + (if j = 2 then 1 / 2 else 0) := by
  simp only [StochasticMatrix.matPow, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  rw [jump.matPow_of_isAbsorbing jump_isAbsorbing_zero,
    jump.matPow_of_isAbsorbing jump_isAbsorbing_two]
  fin_cases j <;> norm_num [jump, jumpProb]

theorem jump_matPow_zero_two (t : ℕ) : jump.matPow t 0 2 = 0 := by
  rw [jump.matPow_of_isAbsorbing jump_isAbsorbing_zero]; norm_num

theorem jump_matPow_two_two (t : ℕ) : jump.matPow t 2 2 = 1 := by
  rw [jump.matPow_of_isAbsorbing jump_isAbsorbing_two]; norm_num

theorem jump_matPow_zero_zero (t : ℕ) : jump.matPow t 0 0 = 1 := by
  rw [jump.matPow_of_isAbsorbing jump_isAbsorbing_zero]; norm_num

theorem jump_matPow_two_zero (t : ℕ) : jump.matPow t 2 0 = 0 := by
  rw [jump.matPow_of_isAbsorbing jump_isAbsorbing_two]; norm_num

theorem jump_absorption' (i : Fin 3) :
    Tendsto (fun t => jump.matPow t i 0 + jump.matPow t i 2) atTop (𝓝 1) := by
  have key : ∀ᶠ t in atTop, jump.matPow t i 0 + jump.matPow t i 2 = 1 := by
    fin_cases i
    · exact Eventually.of_forall fun t =>
        (by rw [jump_matPow_zero_zero, jump_matPow_zero_two]; norm_num :
          jump.matPow t 0 0 + jump.matPow t 0 2 = 1)
    · filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have h := jump_matPow_succ_one s 0
      have h' := jump_matPow_succ_one s 2
      norm_num at h h'
      exact (by rw [h, h']; norm_num : jump.matPow (s + 1) 1 0 + jump.matPow (s + 1) 1 2 = 1)
    · exact Eventually.of_forall fun t =>
        (by rw [jump_matPow_two_zero, jump_matPow_two_two]; norm_num :
          jump.matPow t 2 0 + jump.matPow t 2 2 = 1)
  exact tendsto_const_nhds.congr' (key.mono fun t ht => ht.symm)

theorem jump_absorption (i : Fin 3) :
    Tendsto (fun t => jump.matPow t i 0 + jump.matPow t i (Fin.last 2)) atTop (𝓝 1) :=
  jump_absorption' i

/-- From `1`, absorption takes one step: `u = (0, 1, 0)` solves the first-step equation. -/
example : jump.meanAbsorptionTime 1 = 1 := by
  refine jump.meanAbsorptionTime_eq (by norm_num) jump_isAbsorbing_zero jump_isAbsorbing_two
    jump_absorption (u := ![0, 1, 0]) rfl rfl ?_ 1
  intro i hi0 hi2
  fin_cases i
  · exact absurd rfl hi0
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [jump, jumpProb]
  · exact absurd rfl hi2

/-- From `1`, the chain is absorbed at `2` with probability `1/2`. -/
theorem jump_tendsto_two (i : Fin 3) :
    Tendsto (fun t => jump.matPow t i 2) atTop (𝓝 (![0, 1 / 2, 1] i)) := by
  fin_cases i
  · exact tendsto_const_nhds.congr fun t => (jump_matPow_zero_two t).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h := jump_matPow_succ_one s 2
    norm_num at h
    exact (by rw [h]; norm_num : ![(0 : ℝ), 1 / 2, 1] 1 = jump.matPow (s + 1) 1 2)
  · exact tendsto_const_nhds.congr fun t => (jump_matPow_two_two t).symm

example : jump.absorptionProb 1 2 = 1 / 2 :=
  jump.absorptionProb_eq_of_tendsto (jump_tendsto_two 1)

/-- Conditioned on absorption at `2`, absorption from `1` takes one step: with
`π = (0, 1/2, 1)` and `θ = (0, 1/2, 0)`, `θ 1 / π 1 = 1`. -/
example : jump.condMeanAbsorptionTime 1 2 = 1 := by
  have habs : ∀ i, Tendsto (fun t => jump.matPow t i 2 + jump.matPow t i 0) atTop (𝓝 1) := by
    intro i
    simpa only [add_comm] using jump_absorption' i
  rw [jump.condMeanAbsorptionTime_eq (k' := 0) (by decide) jump_isAbsorbing_two
    jump_isAbsorbing_zero habs jump_tendsto_two (θ := ![0, 1 / 2, 0]) rfl rfl ?_
    (by norm_num)]
  · norm_num
  · intro j hj2 hj0
    fin_cases j
    · exact absurd rfl hj0
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [jump, jumpProb]
    · exact absurd rfl hj2

/-- The chain is symmetric under `i ↦ 2 - i`, so reversing the states preserves the mean
absorption time. -/
example : jump.meanAbsorptionTime (Fin.rev 1) = jump.meanAbsorptionTime 1 :=
  StochasticMatrix.meanAbsorptionTime_rev (fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [jump, jumpProb]) 1

example : jump.condMeanAbsorptionTime (Fin.rev 1) (Fin.rev 2) =
    jump.condMeanAbsorptionTime 1 2 :=
  StochasticMatrix.condMeanAbsorptionTime_rev (fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [jump, jumpProb]) 1 2

end MathlibExtTest.Probability.MarkovChain.AbsorptionTimes
