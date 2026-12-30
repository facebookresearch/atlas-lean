/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.KnockoutTournament
import Mathlib.Tactic

/-!
# Tests for a knockout tournament with a noisy judge

Four answers `0, 1, 2, 3`, of which `0` is preferred: the judge prefers `0` to any other answer
with probability `3/4`, in both orders, and among `1, 2, 3` it is a cycle: `1` beats `2`, `2`
beats `3` and `3` beats `1`, always. So `γ = 1/4`, and every hypothesis is proved.

* `single_comparisons`: with one comparison per match, `0` loses a match with probability at
  most `1/4`, and the champion is `0` with probability at least `1 - 2 · 1/4 = 1/2`.
* `exact_value`: with the answers `0, 1, 2, 3` in this order and one comparison per match, the
  champion is `0` with probability exactly `9/16`: `0` beats `1` with probability `3/4`, `2`
  always beats `3`, and `0` beats `2` with probability `3/4`.
* `majority_matches`: with the matches of `knockout_noisy_judge` for `δ = 1/2`, the champion is `0`
  with probability at least `1/2`, and the tournament makes at most `4 + 96 log 2` comparisons.
-/

open Finset Cslib.MachineLearning.VerifiableRewards.KnockoutTournament
open scoped ENNReal NNReal

namespace CSLibExtTest.MachineLearning.VerifiableRewards.KnockoutTournament

-- A coin that gives `true` with probability `p` and `false` with probability `q = 1 - p`.
noncomputable def coin (p q : ℝ≥0∞) (h : p + q = 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then p else q) (by simpa [Fintype.sum_bool] using h)

theorem quarters : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

-- The judge: `true` when the first answer is preferred.
noncomputable def judge (a b : Fin 4) : PMF Bool :=
  if a = 0 ∧ b ≠ 0 then coin (3 / 4) (1 / 4) quarters
  else if b = 0 ∧ a ≠ 0 then coin (1 / 4) (3 / 4) (by rw [add_comm]; exact quarters)
  else PMF.pure (decide ((a, b) = (1, 2) ∨ (a, b) = (2, 3) ∨ (a, b) = (3, 1)))

theorem judge_left (b : Fin 4) (hb : b ≠ 0) : judge 0 b false = 1 / 4 := by
  simp [judge, hb, coin]

theorem judge_right (b : Fin 4) (hb : b ≠ 0) : judge b 0 true = 1 / 4 := by
  simp [judge, hb, coin]

-- The answers in the bracket.
def answers : Fin (2 ^ 2) → Fin 4 := fun i => ⟨i, by simp⟩

theorem single_comparisons :
    1 - ∑ _r ∈ Icc 1 2, (1 / 4 : ℝ≥0∞) ≤ champion (fun _ a b => judge a b) 2 answers 0 ∧
      1 - ∑ _r ∈ Icc 1 2, (1 / 4 : ℝ≥0∞) = 1 / 2 := by
  refine ⟨knockout_champion _ (fun _ => 1 / 4) (fun r b hb => ?_) 2 answers ⟨0, rfl⟩, ?_⟩
  · rw [judge_left b hb, judge_right b hb]
    exact ⟨le_rfl, le_rfl⟩
  · rw [sum_Icc_succ_top (by norm_num), Icc_self, sum_singleton]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    have hle : (1 / 4 : ℝ≥0∞) + 1 / 4 ≤ 1 :=
      calc (1 / 4 : ℝ≥0∞) + 1 / 4 ≤ 3 / 4 + 1 / 4 :=
            add_le_add (ENNReal.div_le_div_right (by norm_num) _) le_rfl
        _ = 1 := quarters
    rw [ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num

theorem exact_value : champion (fun _ a b => judge a b) 2 answers 0 = 9 / 16 := by
  simp [champion, PMF.bind_apply, tsum_fintype, PMF.map_apply, judge, coin, answers]
  rw [show (({true, false} : Finset Bool).filter (· = true)) = {true} by decide, sum_singleton]
  simp only [↓reduceIte]
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top h34 h34)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)), ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_div]

theorem majority_matches :
    1 - ENNReal.ofReal (1 / 2) ≤ champion (fun r a b => majorityMatch (judge a b)
        (matchLength (1 / 4) (1 / 2) r)) 2 answers 0 ∧
      (comparisons (matchLength (1 / 4) (1 / 2)) 2 : ℝ) ≤ 4 + 96 * Real.log 2 := by
  obtain ⟨h1, -, h3⟩ := knockout_noisy_judge judge (x := 0) (γ := 1 / 4) (δ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (fun b hb => by
      rw [judge_left b hb, judge_right b hb]
      norm_num) 2 answers ⟨0, rfl⟩
  refine ⟨h1, h3.trans_eq ?_⟩
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  ring

end CSLibExtTest.MachineLearning.VerifiableRewards.KnockoutTournament
