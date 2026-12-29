/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.RewardPropagation
import Mathlib.Tactic.NormNum

/-!
# Tests for the speed of a reward along a corridor

* **Ten states, step one half.** In a corridor of $10$ states with $\alpha = 1/2$ and
  $\gamma = 1$, after $10$ episodes the start has the value $2^{-10}$ under TD(0), exactly $1/2$
  under TD(1/2) and $1 - 2^{-10}$ under Monte Carlo.
* **At most one state per episode.** After $5$ episodes TD(0) leaves the state at distance $7$ at
  $0$, for every step and every discount.
* **One episode from the definitions.** One episode of online TD(1/2) with step $1/2$ and discount
  $1$ on a corridor of two states, from zero values and computed update by update, gives the start
  the value $1/4$, the value of the closed form.
* **Backward replay with step one.** One replayed episode gives every state its exact value.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.RewardPropagationTest

open Cslib.Algorithms.Lean.RewardPropagation ProbabilityTheory Finset

example : (tdEpisode (1 / 2) 1 0 10)^[10] (fun _ => 0) 9 = 1 / 2 ^ 10 := by
  rw [(tdZero_iterate (1 / 2) 1 (by norm_num : 9 < 10) 10).1]
  norm_num [binomTail]

example : (tdEpisode (1 / 2) 1 (1 / 2) 10)^[10] (fun _ => 0) 9 = 1 / 2 := by
  rw [tdEpisode_iterate (1 / 2) 1 (1 / 2) (by norm_num : 9 < 10), jumpTail_self]
  norm_num [binomTail, Finset.sum_Icc_succ_top, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial, Nat.factorial]

example : (tdEpisode (1 / 2) 1 1 10)^[10] (fun _ => 0) 9 = 1 - 1 / 2 ^ 10 := by
  rw [tdOne_iterate (1 / 2) 1 (by norm_num : 9 < 10)]
  norm_num

example (α γ : ℝ) : (tdEpisode α γ 0 10)^[5] (fun _ => 0) 7 = 0 :=
  (tdZero_iterate α γ (by norm_num : 7 < 10) 5).2.1 (by norm_num)

-- One episode from zero values, update by update: the start of a corridor of two states gets `1/4`.
example : tdEpisode (1 / 2) 1 (1 / 2) 2 (fun _ => 0) 1 = 1 / 4 := by
  norm_num [tdEpisode, tdStep, tdError, List.range_succ]

-- The closed form gives the same value.
example : (tdEpisode (1 / 2) 1 (1 / 2) 2)^[1] (fun _ => 0) 1 = 1 / 4 := by
  rw [tdEpisode_iterate (1 / 2) 1 (1 / 2) (by norm_num : 1 < 2)]
  norm_num [jumpTail, PowerSeries.convolutionPowerCoeff,
    MathlibExt.Probability.GaltonWatson.linearFractionalMass, Finset.sum_range_succ,
    Fin.sum_univ_succ]

example (γ : ℝ) {j : ℕ} (hj : j < 10) : replayEpisode 1 γ 10 (fun _ => 0) j = γ ^ j :=
  (replayEpisode_iterate 1 γ hj 1).2

end Cslib.Algorithms.Lean.RewardPropagationTest
