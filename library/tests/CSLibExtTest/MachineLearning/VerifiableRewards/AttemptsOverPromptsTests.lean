/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.AttemptsOverPrompts
import Mathlib.Tactic.NormNum.Ineq

/-!
# Tests for several prompts for one question

* Two prompts of rates `0` and `1/2`, one attempt to estimate (`n = 1`) from two attempts per
  prompt (`b = 2`): the success is `1/2`, the stratified estimate has mean `1/2`, the pooled one
  `11/24 < 1/2`.
* One prompt, for `n ≤ b`: the mean of the pass@n estimator in the model of the attempts is the
  integral of `passAtKEstimator` against the binomial law, both equal to pass@n.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AttemptsOverPromptsTests

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval
open Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.VerifiableRewards.AttemptsOverPrompts
open MathlibExt.Probability.FiniteProbability (expectation)

-- The rates `0` and `1/2`.
private noncomputable def rates : Fin 2 → ℝ := ![0, 1 / 2]

private lemma rates_mem : ∀ j, 0 ≤ rates j ∧ rates j ≤ 1 := by
  intro j
  fin_cases j <;> norm_num [rates]

-- The stratified estimate has mean `1/2`.
example : expectation (attemptWeight rates) (stratified 2 1) = 1 / 2 := by
  rw [(attempts_over_prompts rates rates_mem 2 1).2.2.1 (by norm_num)]
  norm_num [rates, Fin.prod_univ_two]

-- The pooled estimate has mean `11/24`.
example : expectation (attemptWeight rates) (pooled 2 1) = 11 / 24 := by
  rw [(attempts_over_prompts rates rates_mem 2 1).2.2.2.1]
  have hP : powersetCard (2 * 1) (univ : Finset (Fin 2 × Fin 2)) =
      {{(0, 0), (0, 1)}, {(0, 0), (1, 0)}, {(0, 0), (1, 1)}, {(0, 1), (1, 0)},
        {(0, 1), (1, 1)}, {(1, 0), (1, 1)}} := by decide
  rw [hP, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp (disch := decide) only [prod_pair]
  norm_num [rates, Nat.choose]

-- One prompt: the mean in the model of the attempts is the integral against the binomial law.
example (b n : ℕ) (hnb : n ≤ b) (p : I) :
    expectation (attemptWeight fun _ : Fin 1 => (p : ℝ)) (stratified b n) =
      ∫ c, passAtKEstimator b n c ∂Bin(b, p) := by
  rw [(attempts_over_prompts (fun _ : Fin 1 => (p : ℝ))
    (fun _ => ⟨p.2.1, p.2.2⟩) b n).2.2.1 hnb, integral_passAtKEstimator hnb, passAtK]
  simp

end Cslib.MachineLearning.VerifiableRewards.AttemptsOverPromptsTests
