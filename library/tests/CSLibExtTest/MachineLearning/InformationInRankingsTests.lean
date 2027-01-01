/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.InformationInRankings

/-!
# What a ranking teaches about scores: tests

* One answer: a best-of-one label and a ranking teach nothing.
* Two answers: a best-of-two label, a ranking and a comparison have the same information.
* Three distinct answers with equal scores: every pair has weight `7/9`, the ranking information is
  `7/12` times the spread of the direction, and the sum of the comparison informations is `9/7`
  times the ranking information.
* Three answers with the weights `1, 2, 3`: the probabilities `1/6, 1/3, 1/2` of a best-of-three
  label, its `25/18` comparisons, its information `5/36` in the direction of the first answer,
  and the bound `59/144` on the information of a ranking.
-/

namespace CSLibExtTest.MachineLearning.InformationInRankingsTests

open Real Finset Cslib.MachineLearning.InformationInRankings

/-! ### One answer -/

-- With one answer, a best-of-one label and a ranking have the information `0`.
example {Y : Type} [DecidableEq Y] (r d : Y → ℝ) (y : Fin 1 → Y) :
    information (fun r => bestLaw r y) r d = 0 ∧ information (fun r => rankLaw r y) r d = 0 := by
  have hy : Function.Injective y := Function.injective_of_subsingleton y
  refine ⟨?_, ?_⟩
  · rw [(information_best r d y).2.1]
    simp
  · rw [(information_ranking r d y).2.1 hy]
    simp

/-! ### Two answers -/

-- With two distinct answers, a best-of-two label, a ranking and a comparison of the two answers
-- have the same information.
example {Y : Type} [DecidableEq Y] (r d : Y → ℝ) (y : Fin 2 → Y) (hy : Function.Injective y) :
    information (fun r => bestLaw r y) r d = information (fun r => rankLaw r ![y 0, y 1]) r d ∧
      information (fun r => rankLaw r y) r d =
        information (fun r => rankLaw r ![y 0, y 1]) r d := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsum : bestLaw r y 0 + bestLaw r y 1 = 1 := by
    rw [← Fin.sum_univ_two]
    exact sum_softmax _
  have hw : pairWeight r y (y 0) (y 1) = 1 :=
    ((information_ranking r d y).2.2.1 hy 0 1 h01).2.2 rfl
  have hIoi0 : Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Ioi (1 : Fin 2) = ∅ := by decide
  refine ⟨?_, ?_⟩
  · rw [(information_best r d y).2.2.1, Fin.sum_univ_two, hIoi0, hIoi1, sum_singleton, sum_empty,
      add_zero, hsum, one_pow, one_mul]
  · rw [(information_ranking r d y).2.1 hy, Fin.sum_univ_two, hIoi0, hIoi1, sum_singleton,
      sum_empty, add_zero, hw, one_mul]

/-! ### Three answers with equal scores -/

-- At equal scores of three distinct answers, every pair has the weight `7/9`, a ranking has the
-- information `7/12` times the spread of the direction, and the three comparisons together have
-- `9/7` times as much.
example {Y : Type} [DecidableEq Y] (r d : Y → ℝ) (y : Fin 3 → Y) (hy : Function.Injective y)
    (hr : ∀ i j, r (y i) = r (y j)) :
    pairWeight r y (y 0) (y 1) = 7 / 9 ∧
    information (fun r => rankLaw r y) r d =
      7 / 12 * ∑ i, (d (y i) - (∑ j, d (y j)) / 3) ^ 2 ∧
    ∑ i, ∑ j ∈ Ioi i, information (fun r => rankLaw r ![y i, y j]) r d =
      9 / 7 * information (fun r => rankLaw r y) r d := by
  have hH : (harmonic 3 : ℝ) = 11 / 6 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  obtain ⟨hw, hinfo⟩ := information_equal_scores r d y hy hr
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  -- a comparison of two answers of equal scores has a quarter of the squared difference
  have hpair : ∀ i j, information (fun r => rankLaw r ![y i, y j]) r d =
      (d (y i) - d (y j)) ^ 2 / 4 := by
    intro i j
    rw [information_pair, hr j i]
    have := exp_pos (r (y i))
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hw 0 1 h01, hH]
    norm_num
  · rw [hinfo, hH]
    norm_num
  · rw [hinfo, hH]
    simp only [hpair, Fin.sum_univ_three]
    have hI0 : Ioi (0 : Fin 3) = {1, 2} := by decide
    have hI1 : Ioi (1 : Fin 3) = {2} := by decide
    have hI2 : Ioi (2 : Fin 3) = ∅ := by decide
    rw [hI0, hI1, hI2, sum_pair (by decide), sum_singleton, sum_empty]
    norm_num
    ring

/-! ### Three answers with the weights `1, 2, 3` -/

-- The scores `0, log 2, log 3` of the answers `0, 1, 2`.
noncomputable def scores : Fin 3 → ℝ := ![0, log 2, log 3]

-- The weights of the three answers.
theorem exp_scores (i : Fin 3) : exp (scores i) = ![1, 2, 3] i := by
  fin_cases i <;> simp [scores, exp_log]

-- The probabilities of a best-of-three label are `1/6, 1/3, 1/2`.
theorem bestLaw_scores (i : Fin 3) : bestLaw scores id i = ![1 / 6, 1 / 3, 1 / 2] i := by
  simp only [bestLaw, softmax, id, exp_scores, Fin.sum_univ_three]
  fin_cases i <;> norm_num

-- A best-of-three label is worth `25/18` comparisons, between `4/3` and `2`; in the direction of
-- the first answer it has the information `5/36`, and a ranking has at most `59/144`.
example : ∑ i, ∑ j ∈ Ioi i, (bestLaw scores id i + bestLaw scores id j) ^ 2 = 25 / 18 ∧
    (4 / 3 : ℝ) ≤ 25 / 18 ∧ (25 / 18 : ℝ) ≤ 2 ∧
    information (fun r => bestLaw r id) scores (Pi.single 0 1) = 5 / 36 ∧
    information (fun r => rankLaw r id) scores (Pi.single 0 1) ≤ 59 / 144 := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := information_best scores (Pi.single (0 : Fin 3) 1) id
  have hsq : 1 + ((3 : ℕ) - 2 : ℝ) * ∑ i, bestLaw scores id i ^ 2 = 25 / 18 := by
    simp only [Fin.sum_univ_three, bestLaw_scores]
    norm_num
  refine ⟨by rw [h4 (by norm_num), hsq], by norm_num, by norm_num, ?_, ?_⟩
  · rw [h1]
    simp only [Fin.sum_univ_three, bestLaw_scores, id]
    norm_num [Pi.single_apply]
  · refine ((information_ranking scores (Pi.single (0 : Fin 3) 1) id).2.2.2
      Function.injective_id).trans_eq ?_
    simp only [information_pair, exp_scores, Fin.sum_univ_three, id]
    have hI0 : Ioi (0 : Fin 3) = {1, 2} := by decide
    have hI1 : Ioi (1 : Fin 3) = {2} := by decide
    have hI2 : Ioi (2 : Fin 3) = ∅ := by decide
    rw [hI0, hI1, hI2, sum_pair (by decide), sum_singleton, sum_empty]
    norm_num [exp_scores, Pi.single_apply]

end CSLibExtTest.MachineLearning.InformationInRankingsTests
