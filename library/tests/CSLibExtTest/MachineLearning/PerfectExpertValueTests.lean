/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PerfectExpertValue
import CSLibExt.MachineLearning.RandomizedHalving
import Mathlib.Tactic.NormNum

/-!
# Tests for the value of prediction with a perfect expert

* The chord $L(m) = d + m/2^d - 1$, $d = \lfloor \log_2 m \rfloor$, at $m = 1, \dots, 5$:
  $0, 1, 3/2, 2, 9/4$.
* With one expert the value is $0$; with three experts it is $3/4$.
* Three experts and two rounds, with predictions $(1, 0, 0)$ and then $(1, 1, 0)$ and outcome $0$
  both times, so that the third expert is always right: randomized halving, which predicts $1$
  with the share of the version space predicting $1$, makes $5/6$ expected mistakes, more than the
  value $3/4$, and the balanced forecaster makes $3/4$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.PerfectExpertValue

open Finset Cslib.MachineLearning.Halving Cslib.MachineLearning.OnlineClassification

/-! ### The chord -/

-- `L(m) = d - 1 + m / 2 ^ d` when `⌊log₂ m⌋ = d`.
private theorem chordLog_of_log {m d : ℕ} (h : Nat.log 2 m = d) :
    chordLog m = (d : ℝ) - 1 + m / 2 ^ d := by
  unfold chordLog
  rw [h]
  ring

/-- $L(1) = 0$, $L(2) = 1$, $L(3) = 3/2$, $L(4) = 2$ and $L(5) = 9/4$. -/
theorem chordLog_values :
    chordLog 1 = 0 ∧ chordLog 2 = 1 ∧ chordLog 3 = 3 / 2 ∧ chordLog 4 = 2 ∧
      chordLog 5 = 9 / 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [chordLog_of_log (d := 0) (Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num))]
    norm_num
  · rw [chordLog_of_log (d := 1) (Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num))]
    norm_num
  · rw [chordLog_of_log (d := 1) (Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num))]
    norm_num
  · rw [chordLog_of_log (d := 2) (Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num))]
    norm_num
  · rw [chordLog_of_log (d := 2) (Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num))]
    norm_num

/-! ### The value for one and three experts -/

/-- With one expert, always right, the least number of expected mistakes that a forecaster can
guarantee is $0$. -/
theorem value_one :
    IsLeast {v : ℝ | ∃ A : List ((Fin 1 → Bool) × Bool) → (Fin 1 → Bool) → unitInterval,
      ∀ S, (∃ j, ∀ e ∈ S, e.1 j = e.2) → expectedMistakes A S ≤ v} 0 := by
  have h := isLeast_perfectExpert (n := 1) le_rfl
  rwa [chordLog_values.1, zero_div] at h

/-- With three experts, one of them always right, the least number of expected mistakes that a
forecaster can guarantee is $3/4$. -/
theorem value_three :
    IsLeast {v : ℝ | ∃ A : List ((Fin 3 → Bool) × Bool) → (Fin 3 → Bool) → unitInterval,
      ∀ S, (∃ j, ∀ e ∈ S, e.1 j = e.2) → expectedMistakes A S ≤ v} (3 / 4) := by
  have h := isLeast_perfectExpert (n := 3) (by norm_num)
  rwa [chordLog_values.2.2.1, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at h

/-! ### Two rounds with three experts -/

-- The three experts, as the coordinates of their predictions.
private def experts : Finset ((Fin 3 → Bool) → Bool) := univ.image fun j x => x j

-- Two rounds: predictions `(1, 0, 0)` and then `(1, 1, 0)`, outcome `0` both times.
private def rounds : List ((Fin 3 → Bool) × Bool) := [(![true, false, false], false),
  (![true, true, false], false)]

private theorem card_versionSpace_nil : (versionSpace experts []).card = 3 := by decide

private theorem countTrue_nil : countTrue experts [] ![true, false, false] = 1 := by decide

private theorem card_versionSpace_one :
    (versionSpace experts [(![true, false, false], false)]).card = 2 := by decide

private theorem countTrue_one :
    countTrue experts [(![true, false, false], false)] ![true, true, false] = 1 := by decide

/-- On these two rounds the third expert is always right. -/
theorem third_expert_right : ∀ e ∈ rounds, e.1 2 = e.2 := by decide

-- Expected mistakes on two rounds.
private theorem expectedMistakes_pair {X : Type*} (A : List (X × Bool) → X → unitInterval)
    (e₁ e₂ : X × Bool) :
    expectedMistakes A [e₁, e₂] =
      |(A [] e₁.1 : ℝ) - e₁.2.toNat| + |(A [e₁] e₂.1 : ℝ) - e₂.2.toNat| :=
  Fin.sum_univ_two fun t : Fin 2 =>
    |(A ([e₁, e₂].take t) [e₁, e₂][t].1 : ℝ) - [e₁, e₂][t].2.toNat|

/-- Randomized halving, which predicts $1$ with the share of the version space predicting $1$,
makes $5/6$ expected mistakes on these two rounds. -/
theorem expectedMistakes_randomizedHalving :
    expectedMistakes (randomizedHalvingPredict experts) rounds = 5 / 6 := by
  rw [rounds, expectedMistakes_pair]
  change |(countTrue experts [] ![true, false, false] : ℝ) / (versionSpace experts []).card -
      (false.toNat : ℕ)| + |(countTrue experts [(![true, false, false], false)]
        ![true, true, false] : ℝ) / (versionSpace experts [(![true, false, false], false)]).card -
      (false.toNat : ℕ)| = 5 / 6
  rw [countTrue_nil, card_versionSpace_nil, countTrue_one, card_versionSpace_one]
  norm_num [abs_of_pos]

/-- The balanced forecaster makes $3/4$ expected mistakes on these two rounds. -/
theorem expectedMistakes_balanced :
    expectedMistakes (balancedPredict experts) rounds = 3 / 4 := by
  rw [rounds, expectedMistakes_pair]
  simp only [balancedPredict, countTrue_nil, card_versionSpace_nil, countTrue_one,
    card_versionSpace_one, one_ne_zero, ↓reduceIte, show (1 : ℕ) ≠ 3 by norm_num,
    show (1 : ℕ) ≠ 2 by norm_num, Set.coe_projIcc, Bool.toNat_false, Nat.cast_zero, sub_zero]
  rw [show (3 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, chordLog_values.1,
    chordLog_values.2.1]
  norm_num

end CSLibExtTest.MachineLearning.PerfectExpertValue
