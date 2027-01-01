/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SurprisinglyPopular
import Mathlib.Tactic

/-! # Tests for the surprisingly popular answer

The example takes the prior $1/2$ and the answer $\mathsf{true}$, standing for "no", given with
probability $7/20$ in the world $\mathsf{true}$ and $1/10$ in the world $\mathsf{false}$: in the
world $\mathsf{true}$ the average predicted share of $\mathsf{true}$ is $659/2790$, below its actual
share $7/20$, while $13/20$ of the respondents give the other answer; the rule picks
$\mathsf{true}$ in that world. Every hypothesis is proved. -/

open MathlibExt.GameTheory.PeerPrediction MathlibExt.GameTheory.SurprisinglyPopular

namespace MathlibExtTest.GameTheory.SurprisinglyPopular

-- The model of the question about Philadelphia: prior 1/2, the answer true with probability
-- 7/20 in the world true and 1/10 in the world false.
private noncomputable def phila : SignalModel Bool Bool where
  prior _ := 1 / 2
  prior_pos _ := by norm_num
  prior_sum := by norm_num
  lik ω s := if ω then (if s then 7 / 20 else 13 / 20) else (if s then 1 / 10 else 9 / 10)
  lik_pos ω s := by cases ω <;> cases s <;> norm_num
  lik_sum ω := by cases ω <;> norm_num

/-- In the world $\mathsf{true}$, the average predicted share of the answer $\mathsf{true}$ is
$659/2790$, below its actual share $7/20$. -/
example : meanPrediction phila true true = 659 / 2790 ∧
    meanPrediction phila true true < phila.lik true true := by
  have h : meanPrediction phila true true = 659 / 2790 := by
    simp only [meanPrediction, SignalModel.peerPosterior, SignalModel.pairLaw,
      SignalModel.signalProb, Fintype.sum_bool, phila]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  simp only [phila]
  norm_num

/-- In the world $\mathsf{true}$ the majority gives the wrong answer, $13/20$ against $7/20$, while
the rule of the surprisingly popular answer picks $\mathsf{true}$ and rejects $\mathsf{false}$. -/
example : phila.lik true true < phila.lik true false ∧
    meanPrediction phila true true < phila.lik true true ∧
    ¬ meanPrediction phila true false < phila.lik true false := by
  have hlt : phila.lik false true < phila.lik true true := by simp only [phila]; norm_num
  refine ⟨by simp only [phila]; norm_num, (meanPrediction_lt_lik_iff phila hlt true true).2 rfl,
    fun h => absurd ((meanPrediction_lt_lik_iff phila hlt true false).1 h) (by decide)⟩

/-- With $\alpha = 7/20 < 1/2$ the majority is wrong in the world $\mathsf{true}$, and with
$\beta = 1/10 < 1/2$ it is right in the world $\mathsf{false}$. -/
example : ¬ phila.lik true false < phila.lik true true ∧
    phila.lik false true < phila.lik false false := by
  have h := majority_iff phila
  constructor
  · rw [h.1]; simp only [phila]; norm_num
  · rw [h.2]; simp only [phila]; norm_num

end MathlibExtTest.GameTheory.SurprisinglyPopular
