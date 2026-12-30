/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.CurtailedGrading
import Mathlib.Tactic.NormNum

/-!
# Tests for grading until the verdict is decided

The questions, $4$ of them in the first examples and $5$ comparisons in the last, are graded in a
uniform order: the set of positions of the right answers is uniform on the sets of $c$ positions.

* With $c = 3$ right answers and the bar $s = 2$, the decision times of the $4$ sets of right
  positions are $2$, $2$, $3$ and $3$, and the mean decision time is $5/2$; the verdict is decided
  after at most $2$ questions with probability $1/2$.
* With $c = 1$ right answer and the bar $s = 2$, the model fails and the mean decision time is
  $15/4$.
* With $5$ comparisons and $c = 4$ wins of the better model, its victory is known after $18/5$
  comparisons on average.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.CurtailedGrading

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.CurtailedGrading

/-- The decision times at the bar $2$ of the $4$ sets of $3$ right answers among $4$ questions are
$2$, $2$, $3$ and $3$. -/
example : decisionTime 2 ({0, 1, 2} : Finset (Fin 4)) = 2 ∧
    decisionTime 2 ({0, 1, 3} : Finset (Fin 4)) = 2 ∧
    decisionTime 2 ({0, 2, 3} : Finset (Fin 4)) = 3 ∧
    decisionTime 2 ({1, 2, 3} : Finset (Fin 4)) = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [decisionTime, Nat.find_eq_iff] <;> decide

/-- With $3$ right answers among $4$ questions in a uniform order and the bar $2$, the mean decision
time is $5/2$. -/
example : ∫ S, (decisionTime 2 S : ℝ)
    ∂(Measure.uniformOfFinset (univ.powersetCard 3 : Finset (Finset (Fin 4)))) = 5 / 2 := by
  have h := integral_decisionTime_of_le (N := 4) (c := 3) (s := 2) (S := id) HasLaw.id
    (by norm_num) (by norm_num) (by norm_num)
  simp only [id] at h
  rw [h]
  norm_num

/-- With $3$ right answers among $4$ questions in a uniform order and the bar $2$, the verdict is
decided after at most $2$ questions with probability $1/2$. -/
example : (Measure.uniformOfFinset (univ.powersetCard 3 : Finset (Finset (Fin 4)))).real
    {S | decisionTime 2 S ≤ 2} = 1 / 2 := by
  have h := measureReal_decisionTime_le (N := 4) (c := 3) (t := 2) (S := id) HasLaw.id
    (by norm_num) 2 (by norm_num)
  simp only [id] at h
  rw [h]
  simp [sum_range_succ, hypergeometricReal, Nat.choose]
  norm_num

/-- With $1$ right answer among $4$ questions in a uniform order and the bar $2$, the mean decision
time is $15/4$. -/
example : ∫ S, (decisionTime 2 S : ℝ)
    ∂(Measure.uniformOfFinset (univ.powersetCard 1 : Finset (Finset (Fin 4)))) = 15 / 4 := by
  have h := integral_decisionTime_of_lt (N := 4) (c := 1) (s := 2) (S := id) HasLaw.id
    (by norm_num) (by norm_num)
  simp only [id] at h
  rw [h]
  norm_num

/-- With $5$ comparisons and $4$ wins of the better model in a uniform order, its victory is known
after $18/5$ comparisons on average. -/
example : ∫ S, (decisionTime (5 / 2 + 1) S : ℝ)
    ∂(Measure.uniformOfFinset (univ.powersetCard 4 : Finset (Finset (Fin 5)))) = 18 / 5 := by
  have h := integral_decisionTime_majority (N := 5) (c := 4) (S := id) HasLaw.id
    (by norm_num) (by norm_num)
  simp only [id] at h
  rw [h]
  norm_num

end MathlibExtTest.Probability.CurtailedGrading
