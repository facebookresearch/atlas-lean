/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.KeepCorrectObjective
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for fine-tuning on own correct answers

* With one answer the objective is the success probability, and with success probability $1$ it is
  the harmonic number.
* With one answer the mean update is the gradient of the success probability.
* Two questions with success probabilities $1/2$ and $1/100$: with one answer both have weight $1$;
  with $64$ answers the first has weight at most $2$ and the second at least $40$.

The second example assumes, as the theorem it applies does, a checker with values in $\{0, 1\}$,
positive probabilities and differentiability at the parameter; the other examples assume nothing.
-/

namespace CSLibExtTest.KeepCorrect

open Finset InnerProductSpace Cslib.MachineLearning.VerifiableRewards
  Cslib.MachineLearning.VerifiableRewards.KeepCorrect
  Cslib.MachineLearning.RejectionSamplingAndBaseline

open scoped Gradient

/-- With one answer the objective is the success probability, and with success probability $1$ it
is the harmonic number. -/
example (q : ℝ) (K : ℕ) :
    keepCorrectObjective 1 q = q ∧ keepCorrectObjective K 1 = harmonic K := by
  refine ⟨keepCorrectObjective_limits.1 q, ?_⟩
  have h := keepCorrectObjective_limits.2.1 K 1
  simp only [sub_self, ne_eq, add_eq_zero, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, zero_div, sum_const_zero, neg_zero] at h
  linarith

/-- With one answer the mean update is the gradient of the success probability. -/
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype Y] (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) {θ : E}
    (hr : ∀ y, r x y = 0 ∨ r x y = 1) (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∑ y : Fin 1 → Y, (∏ i, (p θ x (y i)).toReal) •
        rejectionSamplingUpdate (fun θ x y => (p θ x y).toReal) r x y θ =
      ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
  obtain ⟨h1, h2⟩ := mean_update_eq_gradient p r x 1 hr hpos hdiff
  rw [h1, h2]
  simp

/-- Two questions with success probabilities $1/2$ and $1/100$: with one answer both have weight
$1$; with $64$ answers the first has weight at most $2$ and the second at least $40$. -/
example :
    ∑ j ∈ range 1, (1 - (1 / 2 : ℝ)) ^ j = 1 ∧ ∑ j ∈ range 1, (1 - (1 / 100 : ℝ)) ^ j = 1 ∧
    ∑ j ∈ range 64, (1 - (1 / 2 : ℝ)) ^ j ≤ 2 ∧ 40 ≤ ∑ j ∈ range 64, (1 - (1 / 100 : ℝ)) ^ j := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · have h := ((weight_bounds 64 (q := 1 / 2) (by norm_num) (by norm_num)).2.2
      (by norm_num)).2
    refine h.trans ?_
    norm_num
  · have h := ((weight_bounds 64 (q := 1 / 100) (by norm_num) (by norm_num)).2.2
      (by norm_num)).1
    refine le_trans ?_ h
    have he := Real.exp_one_gt_d9
    have hinv : Real.exp (-1) < 0.37 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    have hmin : min ((64 : ℕ) : ℝ) (1 / 100 : ℝ)⁻¹ = 64 := by norm_num
    rw [hmin]
    nlinarith

end CSLibExtTest.KeepCorrect
