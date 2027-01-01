/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.CalibrationReward
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Tests for rewarding a calibrated confidence

* With $w = 1$ and answers right with probabilities $1/2$, $1/4$ and $9/10$, the answer right with
  probability $9/10$ with confidence $9/10$ is a best pair, and its mean reward is $(9/10)^2$.
* With $w = 2$ and answers right with probabilities $0$ and $1/4$, the surely wrong answer with
  confidence $0$ is a best pair and the other answer is in none.
* With $w = 2$, an answer right with probability $3/4$ earns more than a surely wrong one.
* With the logarithmic score and $w = 1$, an answer right with probability $1/4$ earns less than a
  surely wrong one with some confidence.

Every hypothesis is proved.
-/

namespace CSLibExtTest.CalibrationReward

open MeasureTheory ProbabilityTheory unitInterval
open Cslib.MachineLearning.VerifiableRewards.CalibrationReward

-- Three answers right with probabilities $1/2$, $1/4$ and $9/10$.
private noncomputable def p3 : Fin 3 → I :=
  ![⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩,
    ⟨9 / 10, by norm_num, by norm_num⟩]

-- Two answers right with probabilities $0$ and $1/4$.
private noncomputable def q2 : Fin 2 → I :=
  ![⟨0, le_rfl, zero_le_one⟩, ⟨1 / 4, by norm_num, by norm_num⟩]

/-- With $w = 1$ and three answers right with probabilities $1/2$, $1/4$ and $9/10$, the answer
right with probability $9/10$, stated with confidence $9/10$, is a best pair. -/
example : IsMaxOn (fun z : Fin 3 × ℝ => brierReward 1 (p3 z.1) z.2) (Set.univ ×ˢ Set.Icc 0 1)
    (2, 9 / 10) := by
  refine (isMaxOn_brierReward_iff zero_le_one le_rfl p3 2 (9 / 10)).2 ⟨fun y => ?_, fun _ => ?_⟩
  · rw [← Subtype.coe_le_coe]
    fin_cases y <;> norm_num [p3]
  · norm_num [p3]

/-- With $w = 1$ the mean reward of an answer right with probability $9/10$, stated with confidence
$9/10$, is $(9/10)^2$. -/
example : brierReward 1 ⟨9 / 10, by norm_num, by norm_num⟩ (9 / 10) = (9 / 10) ^ 2 := by
  simp only [brierReward, integral_bernoulliMeasure, smul_eq_mul]
  norm_num

/-- With $w = 2$ and two answers right with probabilities $0$ and $1/4$, below $1 - 1/2$, the surely
wrong answer with confidence $0$ is a best pair. -/
example : IsMaxOn (fun z : Fin 2 × ℝ => brierReward 2 (q2 z.1) z.2) (Set.univ ×ˢ Set.Icc 0 1)
    (0, 0) :=
  (isMaxOn_brierReward_iff_of_one_lt (by norm_num) q2 ⟨0, rfl⟩
    (fun y => by fin_cases y <;> norm_num [q2]) 0 0).2 ⟨rfl, rfl⟩

/-- With the same answers, the answer right with probability $1/4$ is in no best pair. -/
example (c : ℝ) :
    ¬ IsMaxOn (fun z : Fin 2 × ℝ => brierReward 2 (q2 z.1) z.2) (Set.univ ×ˢ Set.Icc 0 1)
      (1, c) := by
  intro h
  have := ((isMaxOn_brierReward_iff_of_one_lt (by norm_num) q2 ⟨0, rfl⟩
    (fun y => by fin_cases y <;> norm_num [q2]) 1 c).1 h).1
  norm_num [q2] at this

/-- With $w = 2$, an answer right with probability $3/4$, stated with confidence $3/4$, earns more
than a surely wrong answer at every confidence. -/
example (c : ℝ) : brierReward 2 ⟨0, le_rfl, zero_le_one⟩ c <
    brierReward 2 ⟨3 / 4, by norm_num, by norm_num⟩ (3 / 4) := by
  simp only [brierReward, integral_bernoulliMeasure, smul_eq_mul]
  norm_num
  nlinarith [sq_nonneg c]

/-- With the logarithmic score and $w = 1$, an answer right with probability $1/4$, below $e^{-1}$,
stated with confidence $1/2$, earns less than a surely wrong answer at some confidence in $(0, 1)$.
-/
example : ∃ c' ∈ Set.Ioo 0 1, logReward 1 ⟨1 / 4, by norm_num, by norm_num⟩ (1 / 2) <
    logReward 1 0 c' := by
  refine logReward_lt one_pos (by norm_num) ?_ ⟨by norm_num, by norm_num⟩
  have := Real.exp_neg_one_gt_d9
  norm_num at this ⊢
  linarith

end CSLibExtTest.CalibrationReward
