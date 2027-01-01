/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.VolunteerLearners
import MathlibExt.GameTheory.VolunteeringDilemma
import Mathlib.Tactic

/-!
# Tests for no-regret learners in the volunteer's dilemma

* The money payoffs $1500$, $1000$ and $0$ of the volunteering dilemma are $1500$ times the payoff
  with $c = 1/3$.
* With $2$ players and $c = 1/3$: every coarse correlated equilibrium has nobody volunteering with
  probability at most $1/5$, a correlated equilibrium reaches $1/5$ with mean payoffs $2/3$, and
  $(1/3)^2 = 1/9 < 1/5$.
* With $3$ players, $c = 1/2$ and regrets at most zero, nobody volunteers in at most $2/5$ of the
  rounds.
* A single player with $c = 1/2$ volunteers in every coarse correlated equilibrium.

The examples on equilibria assume a coarse correlated equilibrium, and the example on learners
assumes at least one round and regrets at most zero; every other hypothesis is proved.
-/

open Finset MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.VolunteerLearners

namespace MathlibExtTest.GameTheory.VolunteerLearners

-- The money payoffs of the volunteering dilemma are 1500 times the payoff with `c = 1/3`.
example {n : ℕ} (j : Fin n) (a : Fin n → Bool) :
    MathlibExt.GameTheory.VolunteeringDilemma.reward j a =
      1500 * ((if ∃ k, a k = true then 1 else 0) - (if a j = true then 1 / 3 else 0)) := by
  unfold MathlibExt.GameTheory.VolunteeringDilemma.reward
  by_cases hj : a j = true
  · have : ∃ k, a k = true := ⟨j, hj⟩
    simp [hj, this]
    norm_num
  · by_cases h0 : a = fun _ => false
    · subst h0
      simp
    · have : ∃ k, a k = true := by
        by_contra hk
        push Not at hk
        exact h0 (funext fun k => by simpa using hk k)
      simp [hj, h0, this]

-- With 2 players and `c = 1/3`: nobody volunteers with probability at most `1/5`.
example {μ : (Fin 2 → Bool) → ℝ}
    (hμ : IsCoarseCorrelatedEq (fun (j : Fin 2) (a : Fin 2 → Bool) =>
      (if a j = true then (1 / 3 : ℝ) else 0) - (if ∃ k, a k = true then 1 else 0)) μ 0) :
    μ (fun _ => false) ≤ 1 / 5 := by
  have := nobody_le (by norm_num) (by norm_num) hμ
  norm_num at this
  linarith

-- With 2 players and `c = 1/3`: a correlated equilibrium reaches `1/5`, with mean payoffs `2/3`.
example : ∃ μ, IsCorrelatedEq (fun (j : Fin 2) (a : Fin 2 → Bool) =>
      (if a j = true then (1 / 3 : ℝ) else 0) - (if ∃ k, a k = true then 1 else 0)) μ 0 ∧
    μ (fun _ => false) = 1 / 5 ∧
    ∀ j, ∑ a, μ a * ((if ∃ k, a k = true then 1 else 0) - (if a j = true then 1 / 3 else 0)) =
      2 / 3 := by
  obtain ⟨μ, h1, h2, h3⟩ := exists_isCorrelatedEq_nobody (n := 2) (by norm_num) (c := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, h1, ?_, fun j => ?_⟩
  · rw [h2]; norm_num
  · rw [h3 j]; norm_num

-- `(1/3) ^ 2 = 1/9 < 1/5`.
example : (1 / 3 : ℝ) ^ ((2 : ℝ) / (2 - 1)) = 1 / 9 ∧
    (1 / 3 : ℝ) ^ ((2 : ℝ) / (2 - 1)) < 1 / 3 * (2 - 1) / (2 - 1 / 3) := by
  have h := rpow_lt_nobody_bound (n := 2) le_rfl (c := 1 / 3) (by norm_num) (by norm_num)
  push_cast at h
  refine ⟨?_, h⟩
  rw [show (2 : ℝ) / (2 - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

-- With 3 players, `c = 1/2` and no regret, nobody volunteers in at most `2/5` of the rounds.
example {T : ℕ} [NeZero T] {play : Fin T → Fin 3 → Bool}
    (hreg : ∀ j b, regret (fun (j : Fin 3) (a : Fin 3 → Bool) =>
      (if a j = true then (1 / 2 : ℝ) else 0) - (if ∃ k, a k = true then 1 else 0)) play j b ≤
        T * 0) :
    (#{t | play t = fun _ => false} : ℝ) / T ≤ 2 / 5 := by
  have := nobody_frequency_le (by norm_num) (by norm_num) hreg
  norm_num at this
  linarith

-- A single player with `c = 1/2` volunteers in every coarse correlated equilibrium.
example {μ : (Fin 1 → Bool) → ℝ}
    (hμ : IsCoarseCorrelatedEq (fun (j : Fin 1) (a : Fin 1 → Bool) =>
      (if a j = true then (1 / 2 : ℝ) else 0) - (if ∃ k, a k = true then 1 else 0)) μ 0) :
    μ (fun _ => false) = 0 := by
  have h := nobody_le (by norm_num) (by norm_num) hμ
  norm_num at h
  exact le_antisymm h (hμ.1.1 _)

end MathlibExtTest.GameTheory.VolunteerLearners
