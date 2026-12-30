/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.WrongAnswerKeys
import Mathlib.Tactic.NormNum

/-!
# Tests for wrong answer keys

* No question: every count is `0`.
* No wrong key: the number of matches is the number of right answers.
* Every key wrong: right answers and matches together are at most the number of questions.
* Four questions, one wrong key and three matches: the number of right answers is between `2` and
  `4`, and both ends occur.
* Two models at the distance `2W`, with one wrong key among three questions.
* The threshold `2W` is sharp: on two questions with one wrong key, two models with one right answer
  each have the scores `2` and `0`.
* Independent errors of the key with `η = 1/10` and `c = 1/2`: accuracy `4/5` gives the mean score
  `73/100`.
* Different matching probabilities can reverse the order: with `η = 1/5`, accuracy `1/2` with
  `c = 1` gives `1/2` and accuracy `11/20` with `c = 0` gives `11/25`.
-/

open Finset
open MathlibExt.Probability.Statistics.WrongAnswerKeys

namespace MathlibExtTest.Probability.Statistics.WrongAnswerKeys

/-! ### No question -/

-- With no question, the number of right answers is `0`.
example {wrong right agree : Fin 0 → Bool} (h : IsGrading wrong right agree) :
    (univ.filter fun q ↦ right q).card = 0 := by
  have := (right_count_bounds h).2.2
  simp only [Fintype.card_fin, mul_zero] at this
  omega

/-! ### No wrong key -/

-- With no wrong key, the score is the accuracy.
example {Q : Type} [Fintype Q] {wrong right agree : Q → Bool} (h : IsGrading wrong right agree)
    (hW : (univ.filter fun q ↦ wrong q).card = 0) :
    (univ.filter fun q ↦ agree q).card = (univ.filter fun q ↦ right q).card := by
  obtain ⟨h1, h2, -⟩ := right_count_bounds h
  simp only [hW, add_zero] at h1 h2
  omega

/-! ### Every key wrong -/

-- With every key wrong, right answers and matches together are at most the number of questions.
example {Q : Type} [Fintype Q] {wrong right agree : Q → Bool} (h : IsGrading wrong right agree)
    (hW : (univ.filter fun q ↦ wrong q).card = Fintype.card Q) :
    (univ.filter fun q ↦ right q).card + (univ.filter fun q ↦ agree q).card ≤
      Fintype.card Q := by
  have := (right_count_bounds h).2.2
  rw [hW] at this
  omega

/-! ### Four questions, one wrong key, three matches -/

-- The number of right answers is between `2` and `4`.
example {wrong right agree : Fin 4 → Bool} (h : IsGrading wrong right agree)
    (hW : (univ.filter fun q ↦ wrong q).card = 1) (hG : (univ.filter fun q ↦ agree q).card = 3) :
    2 ≤ (univ.filter fun q ↦ right q).card ∧ (univ.filter fun q ↦ right q).card ≤ 4 := by
  obtain ⟨h1, h2, h3⟩ := right_count_bounds h
  simp only [hW, hG, Fintype.card_fin] at h1 h2 h3
  omega

-- Both ends occur: `2` right answers and `4` right answers.
example :
    (∃ wrong right agree : Fin 4 → Bool, IsGrading wrong right agree ∧
      (univ.filter fun q ↦ wrong q).card = 1 ∧ (univ.filter fun q ↦ agree q).card = 3 ∧
      (univ.filter fun q ↦ right q).card = 2) ∧
    ∃ wrong right agree : Fin 4 → Bool, IsGrading wrong right agree ∧
      (univ.filter fun q ↦ wrong q).card = 1 ∧ (univ.filter fun q ↦ agree q).card = 3 ∧
      (univ.filter fun q ↦ right q).card = 4 :=
  ⟨exists_grading_of_bounds (by simp) (by norm_num) (by norm_num) (by simp),
    exists_grading_of_bounds (by simp) (by norm_num) (by norm_num) (by simp)⟩

/-! ### Two models at the distance `2W` -/

-- With the first key wrong among three questions, the model that is always right scores one less
-- than the model that matches the wrong key, although it has one more right answer.
example :
    let wrong : Fin 3 → Bool := fun q ↦ decide (q = 0)
    let count : (Fin 3 → Bool) → ℤ := fun f ↦ (univ.filter fun q ↦ f q).card
    count (fun q ↦ !wrong q) - count (fun _ ↦ true) = -1 ∧
      count (fun _ ↦ true) - count (fun q ↦ !wrong q) = 1 := by
  intro wrong count
  obtain ⟨-, -, h1, h2⟩ := score_difference_attained wrong
  have hW : ((univ.filter fun q ↦ wrong q).card : ℤ) = 1 := by decide
  rw [hW] at h1 h2
  exact ⟨h1, h2⟩

-- The threshold `2W` is sharp: the second key is wrong; the first model is right on the first
-- question and matches the wrong key on the second, the second model is wrong on the first
-- question and right on the second. Both have one right answer; the scores are `2` and `0`.
example :
    IsGrading (fun q : Fin 2 ↦ decide (q = 1)) (fun q ↦ decide (q = 0)) (fun _ ↦ true) ∧
      IsGrading (fun q : Fin 2 ↦ decide (q = 1)) (fun q ↦ decide (q = 1)) (fun _ ↦ false) ∧
      (univ.filter fun q : Fin 2 ↦ decide (q = 1)).card = 1 ∧
      (univ.filter fun q : Fin 2 ↦ decide (q = 0)).card = 1 ∧
      (univ.filter fun _ : Fin 2 ↦ true).card = 2 ∧
      (univ.filter fun _ : Fin 2 ↦ false).card = 0 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩ <;> unfold IsGrading <;> decide

/-! ### Independent errors of the key -/

-- With `η = 1/10` and `c = 1/2`, accuracy `4/5` gives the mean score `73/100`, and the differences
-- of accuracies are multiplied by `17/20`.
example :
    (1 - 1 / 10 : ℝ) * (4 / 5) + 1 / 10 * (1 / 2) * (1 - 4 / 5) = 73 / 100 ∧
      (1 - 1 / 10 - 1 / 10 * (1 / 2) : ℝ) = 17 / 20 := by
  norm_num

-- The order of two models is kept when `η (1 + c) < 1`.
example :
    let score : ℝ → ℝ := fun a ↦ ∑ w : Bool, ∑ r : Bool, (if w then 1 / 10 else 1 - 1 / 10) *
      (if r then a else 1 - a) * (if w then (if r then 0 else 1 / 2) else (if r then 1 else 0))
    score (4 / 5) = 73 / 100 ∧ score (1 / 2) < score (4 / 5) := by
  intro score
  obtain ⟨h1, -, -⟩ := mean_score_of_independent_key_errors (1 / 10) (1 / 2) (4 / 5) (4 / 5)
  obtain ⟨-, -, h3⟩ := mean_score_of_independent_key_errors (1 / 10) (1 / 2) (1 / 2) (4 / 5)
  exact ⟨h1.trans (by norm_num), h3 (by norm_num) (by norm_num)⟩

-- With different matching probabilities the order can change: for `η = 1/5`, accuracy `1/2` with
-- `c = 1` gives the mean score `1/2`, and accuracy `11/20` with `c = 0` gives `11/25`.
example :
    (1 - 1 / 5 : ℝ) * (1 / 2) + 1 / 5 * 1 * (1 - 1 / 2) = 1 / 2 ∧
      (1 - 1 / 5 : ℝ) * (11 / 20) + 1 / 5 * 0 * (1 - 11 / 20) = 11 / 25 ∧
      (11 / 25 : ℝ) < 1 / 2 := by
  norm_num

end MathlibExtTest.Probability.Statistics.WrongAnswerKeys
