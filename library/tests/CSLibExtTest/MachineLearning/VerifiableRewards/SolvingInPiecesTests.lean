/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.SolvingInPieces

/-!
# Tests for a long solution found in pieces

For $H = 20$ and $p_i = 1/2$, cuts into $1, 2, 4, 5, 10, 20$ pieces of equal length require
respectively $1048576, 2048, 128, 80, 40, 40$ attempts on average, and no cut requires fewer than
$40$. For $20$ steps that each succeed with probability $9/10$, two pieces of ten steps need fewer
attempts than single steps, but not fewer steps. Two pieces of one and two steps of probability
$1/2$, tried with independent geometric numbers of failed attempts, need $6$ attempts on average.
One step with $0 < p \le 1$ needs $1/p$ attempts; steps that always succeed cost one attempt per
piece. Two pieces with success probabilities $3/4$ and $1/2$ cost more than the piece made of both,
and two pieces with $1/2$ each cost as much. One step with success probability $1/e$ reaches the
lower bound. With no steps and no pieces both counts are $0$, and one empty piece counts as one
attempt and costs $0$ steps.
-/

@[expose] public section

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SolvingInPieces

open Cslib.MachineLearning.VerifiableRewards.SolvingInPieces

-- Twenty steps that each succeed with probability one half.
@[nolint docBlame]
noncomputable def halves : List ℝ := List.replicate 20 (1 / 2)

-- A cut of `n * m` equal steps into `n` pieces of `m` steps.
@[nolint docBlame]
noncomputable def blocks (n m : ℕ) (p : ℝ) : List (List ℝ) := List.replicate n (List.replicate m p)

/-- The cut into pieces of equal steps is a cut of the steps. -/
example (n m : ℕ) (p : ℝ) : (blocks n m p).flatten = List.replicate (n * m) p := by
  simp [blocks, List.flatten_replicate_replicate]

/-- For all real $p$, the attempt-count expression of $n$ pieces of $m$ equal entries is $n/p^m$,
with division by zero giving $0$. For $0 < p \le 1$, it is the mean number of attempts in the retry
model. -/
example (n m : ℕ) (p : ℝ) : meanAttempts (blocks n m p) = n * (1 / p ^ m) := by
  simp [meanAttempts, blocks]

/-- Without a cut, twenty steps of probability $1/2$ need $1048576$ attempts on average. -/
example : meanAttempts [halves] = 1048576 := by
  rw [(meanAttempts_pieces halves []).2.2.1]
  norm_num [halves]

/-- For twenty steps of probability $1/2$, cuts into 2, 4, 5 and 10 pieces of equal length need
$2048$, $128$, $80$ and $40$ attempts on average. -/
example : meanAttempts (blocks 2 10 (1 / 2)) = 2048 ∧ meanAttempts (blocks 4 5 (1 / 2)) = 128 ∧
    meanAttempts (blocks 5 4 (1 / 2)) = 80 ∧ meanAttempts (blocks 10 2 (1 / 2)) = 40 := by
  simp only [meanAttempts, blocks]
  norm_num

/-- Single steps need $40$ attempts on average, and no cut needs fewer. -/
example (L : List (List ℝ)) (hL : L.flatten = halves) :
    meanAttempts (halves.map fun p => [p]) = 40 ∧
      meanAttempts (halves.map fun p => [p]) ≤ meanAttempts L := by
  refine ⟨?_, meanAttempts_single_le halves (fun p hp => ?_) L hL⟩
  · rw [(meanAttempts_pieces halves []).2.2.2]
    norm_num [halves]
  · simp only [halves, List.mem_replicate] at hp
    rw [hp.2]
    norm_num

/-- For twenty steps of probability $9/10$, two pieces of ten steps need fewer attempts on
average than single steps. -/
example : meanAttempts (blocks 2 10 (9 / 10)) < meanAttempts (blocks 20 1 (9 / 10)) := by
  simp only [meanAttempts, blocks]
  norm_num

/-- For twenty steps of probability $9/10$, single steps need at most as many steps on average as
two pieces of ten steps. -/
example : meanSteps (blocks 20 1 (9 / 10)) ≤ meanSteps (blocks 2 10 (9 / 10)) := by
  have h := meanSteps_single_le (List.replicate 20 (9 / 10)) (fun p hp => ?_)
    (blocks 2 10 (9 / 10)) (by simp [blocks])
  · simpa [blocks, List.map_replicate] using h
  · rw [(List.mem_replicate.1 hp).2]
    norm_num

/-- Two pieces of one and two steps of probability $1/2$, tried one after another until their
first successes with independent geometric numbers of failed attempts, need $2 + 4 = 6$ attempts
on average. -/
example : ∫ ω, ∑ k, ((ω k : ℝ) + 1) ∂(MeasureTheory.Measure.pi fun k :
      Fin ([[1 / 2], [1 / 2, 1 / 2]] : List (List ℝ)).length =>
      ProbabilityTheory.geometricMeasure
        (Set.projIcc 0 1 zero_le_one (([[1 / 2], [1 / 2, 1 / 2]] : List (List ℝ)).get k).prod)) =
    6 := by
  rw [(meanAttempts_pieces [] [[1 / 2], [1 / 2, 1 / 2]]).1 (by norm_num)]
  simp [meanAttempts]
  norm_num

/-- For all real $p$, the attempt-count and step-count expressions of a singleton both equal $1/p$.
For $0 < p \le 1$, these are the corresponding mean counts in the retry model. -/
example (p : ℝ) : meanAttempts [[p]] = 1 / p ∧ meanSteps [[p]] = 1 / p := by
  simp [meanAttempts, meanSteps]

/-- Steps that always succeed cost one attempt per piece: three of them in two pieces cost two
attempts, and in one piece one attempt. -/
example : meanAttempts [[1], [1, 1]] = 2 ∧ meanAttempts [[1, 1, 1]] = 1 := by
  simp [meanAttempts]
  norm_num

/-- Two pieces with success probabilities $3/4$ and $1/2$ cost more attempts than the piece made
of both, since $3/4 + 1/2 > 1$. -/
example : meanAttempts ([] ++ [[3 / 4] ++ [1 / 2]] ++ []) <
    meanAttempts ([] ++ [[3 / 4], [1 / 2]] ++ []) := by
  refine ((meanAttempts_split [] [] [3 / 4] [1 / 2]).2 (by norm_num) (by norm_num)).2.2.2 ?_
  norm_num

/-- Two pieces with success probabilities $1/2$ and $1/2$ cost as many attempts as the piece made
of both. -/
example : meanAttempts [[1 / 2], [1 / 2]] = meanAttempts [[1 / 2, 1 / 2]] := by
  simp [meanAttempts]
  norm_num

/-- One step with success probability $1/e$ reaches the lower bound $e \log e = e$. -/
example : Real.exp 1 * ([Real.exp (-1)].map fun p => Real.log (1 / p)).sum =
    meanAttempts [[Real.exp (-1)]] :=
  ((exp_one_mul_sum_log_le_meanAttempts [Real.exp (-1)] (by simp [Real.exp_pos])
    [[Real.exp (-1)]] (by simp)).2).2 (by simp)

/-- One step with success probability $1/2$ stays above the lower bound. -/
example : Real.exp 1 * ([(1 : ℝ) / 2].map fun p => Real.log (1 / p)).sum ≤ meanAttempts [[1 / 2]] :=
  (exp_one_mul_sum_log_le_meanAttempts [1 / 2] (by norm_num) [[1 / 2]] (by simp)).1

/-- With no steps and no pieces both counts are $0$. One empty piece counts as one attempt and costs
$0$ steps. -/
example : (meanAttempts [] = 0 ∧ meanSteps [] = 0) ∧
    meanAttempts [[]] = 1 ∧ meanSteps [[]] = 0 := by
  simp [meanAttempts, meanSteps]

end CSLibExtTest.MachineLearning.VerifiableRewards.SolvingInPieces
