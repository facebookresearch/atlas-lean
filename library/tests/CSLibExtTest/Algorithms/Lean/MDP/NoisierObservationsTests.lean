/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.NoisierObservations

/-!
# Tests for noisier observations

Two states that never change, two actions that guess the state, reward `1` for a right guess and
`0` otherwise, the belief `(1/2, 1/2)`, the horizon `2` and no discount.

* Without a sensor the value is `1`: each guess is right with probability `1/2`.
* With a sensor that is right with probability `3/4`, a garbling of the perfect sensor, the value is
  `5/4`.
* With a perfect sensor the value is `3/2`: the first guess is made before any observation.

The order of the three values also follows from the comparison theorems, whose hypotheses are
proved here.
-/

open Finset Cslib.Algorithms.Lean.MarkovDecision
open Cslib.Algorithms.Lean.MarkovDecision.NoisierObservations

namespace CSLibExtTest.Algorithms.Lean.MDP.NoisierObservations

/-- Guessing a state that never changes: reward `1` for a right guess. -/
noncomputable def guess : MDP (Fin 2) (Fin 2) ℝ where
  reward s a := if a = s then 1 else 0
  prob s _ s' := if s' = s then 1 else 0

/-- The noise of a sensor that is right with probability `3/4`. -/
noncomputable def flip : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ o w => if w = o then 3 / 4 else 1 / 4

/-- The sensor that is right with probability `3/4`. -/
noncomputable def noisy : POMDP (Fin 2) (Fin 2) (Fin 2) ℝ := garble (perfect guess) flip

/-- The uniform belief. -/
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- A largest value over two actions is the larger of the two values. -/
theorem sup'_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · refine sup'_le _ _ fun a _ => ?_
    fin_cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))

/-- **Without a sensor the value is `1`.** -/
theorem value_blind_guess : value (blind guess) 1 2 half = 1 := by
  simp only [value, sup'_two, Fintype.sum_unique, beliefStep, beliefReward, dotProduct, blind,
    guess, half, Fin.sum_univ_two]
  norm_num

/-- **With a sensor right with probability `3/4` the value is `5/4`.** -/
theorem value_noisy_guess : value noisy 1 2 half = 5 / 4 := by
  simp only [value, sup'_two, beliefStep, beliefReward, dotProduct, noisy, garble, perfect, flip,
    guess, half, Fin.sum_univ_two]
  norm_num

/-- **With a perfect sensor the value is `3/2`.** -/
theorem value_perfect_guess : value (perfect guess) 1 2 half = 3 / 2 := by
  simp only [value, sup'_two, beliefStep, beliefReward, dotProduct, perfect, guess, half,
    Fin.sum_univ_two]
  norm_num

/-- The sensor right with probability `3/4` has nonnegative observation probabilities. -/
theorem noisy_obs_nonneg (a s' w : Fin 2) : 0 ≤ noisy.obs a s' w := by
  simp only [noisy, garble, perfect, flip, Fin.sum_univ_two]
  fin_cases s' <;> fin_cases w <;> norm_num

/-- The observation probabilities of the sensor right with probability `3/4` sum to one. -/
theorem noisy_obs_sum (a s' : Fin 2) : ∑ w, noisy.obs a s' w = 1 := by
  simp only [noisy, garble, perfect, flip, Fin.sum_univ_two]
  fin_cases s' <;> norm_num

/-- **The order of the three values from the comparison theorems.** No sensor gives at most the
noisy sensor, which gives at most the perfect sensor. -/
theorem values_ordered :
    value (blind guess) 1 2 half ≤ value noisy 1 2 half ∧
      value noisy 1 2 half ≤ value (perfect guess) 1 2 half :=
  ⟨value_blind_le noisy noisy_obs_sum zero_le_one 2 half,
    value_garble_le (perfect guess) (fun _ o w => by unfold flip; split_ifs <;> norm_num)
      (fun _ o => by fin_cases o <;> simp [flip, Fin.sum_univ_two] <;> norm_num) zero_le_one 2 half⟩

/-- **The perfect sensor from the formula of its value.** The first guess is right with probability
`1/2`, and the second guess is always right. -/
theorem value_perfect_guess_formula :
    value (perfect guess) 1 2 half = univ.sup' univ_nonempty fun a =>
      ∑ s, half s * qValue guess 1 (FiniteHorizon.finiteHorizonValue guess 1 1) s a :=
  value_perfect_succ guess (fun s a s' => by
      change 0 ≤ (if s' = s then (1 : ℝ) else 0)
      split_ifs <;> norm_num) 1 1
    (fun s => by fin_cases s <;> norm_num [half])

/-- **No sensor as the best fixed sequence of guesses.** -/
theorem value_blind_guess_openLoop :
    value (blind guess) 1 2 half =
      univ.sup' univ_nonempty fun as : Fin 2 → Fin 2 => openLoopValue guess 1 2 as half :=
  value_blind guess zero_le_one 2 half

end CSLibExtTest.Algorithms.Lean.MDP.NoisierObservations
