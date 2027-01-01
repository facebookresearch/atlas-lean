/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.MajorityVoteGibbs
import Mathlib.Tactic

/-! # Tests for the majority vote and the Gibbs classifier

One input of weight $1$ with the label true, and three classifiers of weight $1/3$, the first two
answering true and the third false: the Gibbs risk is $1/3$, the disagreement $4/9$, and the C-bound
is $0$, the risk of the vote, while twice the Gibbs risk is $2/3$. Two classifiers of weight $1/2$
that disagree give the vote the risk $1$, twice the Gibbs risk $1/2$.

The hypotheses of the C-bound are proved for the example with three classifiers; the statement that
the factor $2$ is attained has no hypothesis. -/

namespace CSLibExtTest.MachineLearning.MajorityVoteGibbs

open Cslib.MachineLearning.MajorityVoteGibbs MathlibExt.Probability.FiniteProbability

-- three classifiers, the first two answering true and the third false
private def cls : Fin 3 → Unit → Bool := fun h _ => decide (h ≠ 2)

-- the law on the single input, the uniform law on the three classifiers, and the label true
private noncomputable def P1 : Unit → ℝ := fun _ => 1
private noncomputable def ρ3 : Fin 3 → ℝ := fun _ => 1 / 3
private def yt : Unit → Bool := fun _ => true

/-- The Gibbs risk is $1/3$, the disagreement $4/9$ and the risk of the vote $0$. -/
example : gibbsRisk P1 ρ3 yt cls = 1 / 3 ∧
    disagreement P1 ρ3 cls = 4 / 9 ∧
    mvRisk P1 ρ3 yt cls = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [gibbsRisk, disagreement, mvRisk, margin, expectation, cls, P1, ρ3, yt,
      Fin.sum_univ_three]

/-- The C-bound is $0$ there, while twice the Gibbs risk is $2/3$. -/
example : 1 - (1 - 2 * gibbsRisk P1 ρ3 yt cls) ^ 2 /
      (1 - 2 * disagreement P1 ρ3 cls) = 0 ∧
    2 * gibbsRisk P1 ρ3 yt cls = 2 / 3 := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [gibbsRisk, disagreement, expectation, cls, P1, ρ3, yt, Fin.sum_univ_three]

/-- The C-bound applies: its hypotheses hold for these classifiers. -/
example : mvRisk P1 ρ3 yt cls ≤
    1 - (1 - 2 * gibbsRisk P1 ρ3 yt cls) ^ 2 /
      (1 - 2 * disagreement P1 ρ3 cls) :=
  mvRisk_le_cBound (fun _ => by norm_num [P1]) (by simp [P1])
    (by norm_num [ρ3, Fin.sum_univ_three]) _ _
    (by norm_num [gibbsRisk, expectation, cls, P1, ρ3, yt, Fin.sum_univ_three])

/-- Two classifiers of weight $1/2$ that disagree give the vote the risk $1$, twice the Gibbs
risk $1/2$. -/
example :
    mvRisk (fun _ : Unit => 1) (fun _ : Bool => 1 / 2) (fun _ => true) (fun h _ => h) = 1 := by
  have h := mvRisk_eq_two_mul_gibbsRisk
  rw [h.1, h.2]
  norm_num

end CSLibExtTest.MachineLearning.MajorityVoteGibbs
