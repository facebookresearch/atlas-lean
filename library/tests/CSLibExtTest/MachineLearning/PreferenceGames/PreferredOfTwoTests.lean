/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.PreferredOfTwo

/-!
# Tests for keeping the preferred of two answers

* Rock, paper, scissors, from the policy `(35, 33, 32) / 100`: one round gives exactly
  `(3465, 3399, 3136) / 10000`, and the relative entropy of the uniform law, the von Neumann winner,
  to the policy strictly increases.
* Two answers, the first preferred to the second with probability `3/4` (`δ = 1/4`), from
  `(1/2, 1/2)`: after `T` rounds the odds against the first answer are at most `(2/3)^T`.
-/

namespace CSLibExtTest.MachineLearning.PreferenceGame.PreferredOfTwo

open Finset Cslib.MachineLearning.PreferenceGame

-- Rock (0), paper (1), scissors (2): paper beats rock, scissors beats paper, rock beats scissors.
private noncomputable def rps : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 0, 1], ![1, 1 / 2, 0], ![0, 1, 1 / 2]]

-- The preferences are nonnegative.
private theorem rps_nonneg (y z : Fin 3) : 0 ≤ rps y z := by
  fin_cases y <;> fin_cases z <;> norm_num [rps]

-- The preferences of two answers against each other add up to `1`.
private theorem rps_add (y z : Fin 3) : rps y z + rps z y = 1 := by
  fin_cases y <;> fin_cases z <;> norm_num [rps]

-- The starting policy.
private noncomputable def π₀ : Fin 3 → ℝ := ![35 / 100, 33 / 100, 32 / 100]

/-- Rock, paper, scissors: one round from `(35, 33, 32) / 100` gives
`(3465, 3399, 3136) / 10000`. -/
example : preferredOfTwo rps π₀ = ![3465 / 10000, 3399 / 10000, 3136 / 10000] := by
  funext y
  fin_cases y <;> simp [preferredOfTwo, rps, π₀, Fin.sum_univ_three] <;> norm_num

/-- Rock, paper, scissors: starting from `(35, 33, 32) / 100`, the relative entropy of the uniform
law to the policy strictly increases in one round. -/
example : ∑ y, (1 / 3 : ℝ) * Real.log ((1 / 3) / π₀ y) <
    ∑ y, (1 / 3 : ℝ) * Real.log ((1 / 3) / preferredOfTwo rps π₀ y) := by
  have h := preferred_of_two_moves_away_from_winner rps rps_nonneg rps_add π₀ (fun _ ↦ 1 / 3)
    (fun y ↦ by fin_cases y <;> norm_num [π₀])
    (by simp [π₀, Fin.sum_univ_three]; norm_num) (fun _ ↦ by norm_num)
    (by simp)
    (fun y ↦ by fin_cases y <;> simp [rps, Fin.sum_univ_three] <;> norm_num)
  refine lt_of_le_of_ne h.1 fun heq ↦ ?_
  have := (h.2.1 heq.symm) 0
  simp [rps, π₀, Fin.sum_univ_three] at this
  norm_num at this

-- Two answers, the first preferred to the second with probability `3/4`.
private noncomputable def two : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 3 / 4], ![1 / 4, 1 / 2]]

/-- Two answers, the first preferred with probability `3/4`, from `(1/2, 1/2)`: after `T` rounds
the odds against the first answer are at most `(2/3)^T`. -/
example (T : ℕ) :
    (1 - (preferredOfTwo two)^[T] ![1 / 2, 1 / 2] 0) / (preferredOfTwo two)^[T] ![1 / 2, 1 / 2] 0 ≤
      1 / (3 / 2) ^ T := by
  have h := (preferred_of_two_condorcet_odds two
    (fun y z ↦ by fin_cases y <;> fin_cases z <;> norm_num [two])
    (fun y z ↦ by fin_cases y <;> fin_cases z <;> norm_num [two]) ![1 / 2, 1 / 2]
    (fun y ↦ by fin_cases y <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num) 0
    (by norm_num) (δ := 1 / 4) (by norm_num)
    (fun z hz ↦ by fin_cases z <;> simp_all [two]; norm_num) T).2
  refine h.trans_eq ?_
  norm_num

end CSLibExtTest.MachineLearning.PreferenceGame.PreferredOfTwo
