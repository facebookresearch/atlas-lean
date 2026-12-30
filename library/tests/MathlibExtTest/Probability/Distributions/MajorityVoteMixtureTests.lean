/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.MajorityVoteMixture
import Mathlib.Tactic

/-!
# Tests for majority votes over several questions

* `example_votes`: two questions with weights `3/5` and `2/5` and probabilities `4/5` and `2/5`
  of a right answer: one answer per question is right with probability `16/25`, the majority of
  three with probability `424/625`, the limit is `3/5`, and seven answers do better than five
  and than nine.
* `three_beat_one_example`: in the same example, `∑ m p (1 - p) (2 p - 1) = 24/625 > 0`, so three
  votes beat one.
* `fair_questions`: for `p = 1/2` the majority is right with probability `1/2` for every odd
  number of answers, and two more answers change nothing.
* `sure_questions`: for `p = 0` and `p = 1` two more answers change nothing.
* `signed_weights`: the gain formula with the weights `2` and `-1`.
* `low_accuracy_limit`: for `p = 2/5` the probability that the majority is right tends to `0`.
-/

open Finset Filter Topology ProbabilityTheory
open MathlibExt.Probability.Distributions.MajorityVoteMixture

namespace MathlibExtTest.Probability.Distributions.MajorityVoteMixture

theorem example_votes :
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 1 1 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) =
      16 / 25 ∧
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 3 2 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) =
      424 / 625 ∧
    Tendsto (fun k : ℕ => ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x *
      binomTail (2 * k + 1) (k + 1) ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x)) atTop (𝓝 (3 / 5)) ∧
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 5 3 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) <
      ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 7 4 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) ∧
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 9 5 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) <
      ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 7 4 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) := by
  obtain ⟨-, h1, h3, hlim, hk⟩ := majority_vote_example
  exact ⟨h1, h3, hlim, ((hk 2).1).mpr (by norm_num), ((hk 3).2).mpr (by norm_num)⟩

theorem three_beat_one_example :
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x *
      (1 - (![4 / 5, 2 / 5] : Fin 2 → ℝ) x) * (2 * (![4 / 5, 2 / 5] : Fin 2 → ℝ) x - 1)) =
        24 / 625 ∧
    ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 1 1 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) <
      ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * binomTail 3 2 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) := by
  have hS : ∑ x, (![3 / 5, 2 / 5] : Fin 2 → ℝ) x * ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x *
      (1 - (![4 / 5, 2 / 5] : Fin 2 → ℝ) x) * (2 * (![4 / 5, 2 / 5] : Fin 2 → ℝ) x - 1)) =
        24 / 625 := by
    simp [Fin.sum_univ_two]
    norm_num
  refine ⟨hS, ?_⟩
  rw [(mixture_majority_succ_sub _ _ 0).2, hS]
  norm_num

theorem fair_questions (k : ℕ) :
    binomTail (2 * k + 1) (k + 1) (1 / 2) = 1 / 2 ∧
      binomTail (2 * (k + 1) + 1) (k + 2) (1 / 2) = binomTail (2 * k + 1) (k + 1) (1 / 2) := by
  have h := (tendsto_mixture_majority (ι := Fin 1)).1 k (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact ⟨by linarith, (majority_succ_sub k (1 / 2)).2.2.2 (Or.inr (Or.inl rfl))⟩

theorem sure_questions (k : ℕ) :
    binomTail (2 * (k + 1) + 1) (k + 2) 0 = binomTail (2 * k + 1) (k + 1) 0 ∧
      binomTail (2 * (k + 1) + 1) (k + 2) 1 = binomTail (2 * k + 1) (k + 1) 1 :=
  ⟨(majority_succ_sub k 0).2.2.2 (Or.inl rfl), (majority_succ_sub k 1).2.2.2 (Or.inr (Or.inr rfl))⟩

theorem signed_weights :
    ∑ x, (![2, -1] : Fin 2 → ℝ) x * binomTail 3 2 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) -
      ∑ x, (![2, -1] : Fin 2 → ℝ) x * binomTail 1 1 ((![4 / 5, 2 / 5] : Fin 2 → ℝ) x) = 6 / 25 := by
  have h := (mixture_majority_succ_sub (![2, -1] : Fin 2 → ℝ) (![4 / 5, 2 / 5] : Fin 2 → ℝ) 0).1
  simp only [Nat.reduceMul, Nat.reduceAdd] at h
  rw [h]
  simp [Fin.sum_univ_two]
  norm_num

theorem low_accuracy_limit :
    Tendsto (fun k : ℕ => binomTail (2 * k + 1) (k + 1) (2 / 5)) atTop (𝓝 0) := by
  have h := (tendsto_mixture_majority (ι := Fin 1)).2.2.1 (2 / 5) (by norm_num) (by norm_num)
  have hL : majorityLimit (2 / 5) = 0 := by norm_num [majorityLimit]
  rwa [hL] at h

end MathlibExtTest.Probability.Distributions.MajorityVoteMixture
