/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IteratedGamePureStrategy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for `Domains.Biology.Ecology.IteratedGamePureStrategy`

* always-defect and always-cooperate, as memory-one strategies, are pure, and a strategy that
  cooperates with probability `1 / 2` is not;
* always-defect against always-cooperate ends every round in `DC`, so its round distribution puts
  weight `1` on `DC` and its discounted mean distribution is `(0, 0, 1, 0)`;
* always-cooperate against itself ends every round in mutual cooperation. -/

namespace DomainsTest.Biology.Ecology.IteratedGamePureStrategy

open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IteratedGamePureStrategy

/-- Always defect, as the memory-one strategy `(0, 0, 0, 0; 0)`. -/
noncomputable def allDefect : Strategy :=
  memoryOne ![0, 0, 0, 0] 0

/-- Always cooperate, as the memory-one strategy `(1, 1, 1, 1; 1)`. -/
noncomputable def allCooperate : Strategy :=
  memoryOne ![1, 1, 1, 1] 1

theorem allDefect_coop (t : ℕ) (h : Fin t → Fin 4) : allDefect.coop t h = 0 := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [allDefect, memoryOne_coop_succ]
    generalize h (Fin.last t) = o
    fin_cases o <;> rfl

theorem allCooperate_coop (t : ℕ) (h : Fin t → Fin 4) : allCooperate.coop t h = 1 := by
  cases t with
  | zero => rfl
  | succ t =>
    simp only [allCooperate, memoryOne_coop_succ]
    generalize h (Fin.last t) = o
    fin_cases o <;> rfl

theorem isPure_allDefect : IsPure allDefect :=
  fun t h => Or.inl (allDefect_coop t h)

theorem isPure_allCooperate : IsPure allCooperate :=
  fun t h => Or.inr (allCooperate_coop t h)

/- A strategy that cooperates with probability `1 / 2` in the first round is not pure. -/
example : ¬ IsPure (memoryOne ![1, 1, 1, 1] (1 / 2) (hp₀ := by norm_num)) := by
  intro h
  rcases h 0 Fin.elim0 with h' | h' <;> norm_num [memoryOne_coop_zero] at h'

theorem play_allDefect_allCooperate : play allDefect allCooperate = fun _ => 2 :=
  play_eq_of_forall fun t => outcome_eq_two (by simp [allDefect_coop]) (allCooperate_coop _ _)

example (t : ℕ) : outcomeDist allDefect allCooperate t 2 = 1 := by
  rw [outcomeDist_of_isPure isPure_allDefect isPure_allCooperate, play_allDefect_allCooperate]
  simp

example (t : ℕ) : outcomeDist allDefect allCooperate t 0 = 0 := by
  rw [outcomeDist_of_isPure isPure_allDefect isPure_allCooperate, play_allDefect_allCooperate]
  simp

/- Against always-cooperate, always-defect earns the temptation `T` in every round. -/
example {R S T P δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    discountedDist allDefect allCooperate δ ⬝ᵥ ![R, S, T, P] = T := by
  rw [dotProduct_discountedDist_of_isPure isPure_allDefect isPure_allCooperate hδ₀ hδ₁,
    play_allDefect_allCooperate]
  simp only [Matrix.cons_val, tsum_mul_right, tsum_geometric_of_lt_one hδ₀ hδ₁]
  field_simp [show (1 - δ) ≠ 0 by linarith]

example (t : ℕ) : play allCooperate allCooperate t = 0 :=
  (coop_play_self_eq_one_iff allCooperate t).1 (allCooperate_coop _ _)

end DomainsTest.Biology.Ecology.IteratedGamePureStrategy
