/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HarvestingControlledStock
import Mathlib.Tactic.NormNum

/-! Regression checks for coefficients, all effort regimes, and the controlled HJB. -/

open Set MeasureTheory
open scoped NNReal

namespace DomainsTest.Biology.Ecology.StochasticHarvesting

open Domains.Biology.Ecology.StochasticHarvesting

private noncomputable def p : Params :=
  ⟨3, 2, 1, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

example : drift p (fun _ => 2) 1 1 = 0 ∧ diffusion p 1 = 3 ∧ profit p 1 1 = 3 := by
  norm_num [p, drift, diffusion, profit]

example : feedback p 1 4 = 0 ∧ feedback p 1 1 = 3 / 4 ∧ feedback p 1 (-2) = 2 := by
  norm_num [p, feedback, marginal, projected, clampEffort, min_def, max_def]

example : projected p 0 = 0 ∧ projected p 8 = 2 := by
  norm_num [p, projected, clampEffort, min_def, max_def]

example : maxHamiltonian p (-1) = 0 ∧ maxHamiltonian p 3 = 9 / 8 ∧
    maxHamiltonian p 9 = 10 := by
  norm_num [p, maxHamiltonian, effortHamiltonian, projected, clampEffort, min_def, max_def]

example : controlledRhs p (fun _ => 2) 1 4 1 2 1 = 8 ∧
    reducedRhs p (fun _ => 2) 1 4 1 2 = 65 / 8 := by
  norm_num [p, controlledRhs, reducedRhs, generator, diffusion, drift, profit, maxHamiltonian,
    effortHamiltonian, marginal, projected, clampEffort, min_def, max_def]

example : reducedRhs p (fun _ => 2) (1 / 12) 0 0 0 = 0 := by
  apply (zero_candidate_rhs p _ _ ?_).1
  norm_num [p]

example : valueFeedback p (fun _ _ => 0) 0 1 = 5 / 4 := by
  norm_num [p, valueFeedback, stockDerivative, feedback, marginal, projected, clampEffort,
    min_def, max_def]

private noncomputable def candidate (t x : ℝ) : ℝ := t + x ^ 2

private theorem candidate_slope (t x : ℝ) (hx : 0 ≤ x) :
    stockDerivative candidate t x = 2 * x := by
  have h : HasDerivAt (candidate t) (2 * x) x := by
    change HasDerivAt (fun y : ℝ => t + y ^ 2) (2 * x) x
    convert (hasDerivAt_pow 2 x).const_add t using 1
    norm_num
  rcases hx.eq_or_lt with he | hpos
  · subst x
    exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  · rw [stockDerivative, derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]
    exact h.deriv

example : timeDerivative 2 candidate 0 1 = 1 := by
  have h : HasDerivAt (fun t => candidate t 1) 1 0 := (hasDerivAt_id 0).add_const (1 ^ 2 : ℝ)
  exact h.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)) 0 (by norm_num [mem_Icc]))

example : stockSecondDerivative candidate 0 1 = 2 := by
  unfold stockSecondDerivative
  rw [derivWithin_congr (fun x hx => candidate_slope 0 x hx) (candidate_slope 0 1 (by norm_num)),
    derivWithin_of_mem_nhds (Ici_mem_nhds (by norm_num : (0 : ℝ) < 1))]
  simp

example : valueFeedback p candidate 0 1 = 1 / 4 := by
  rw [valueFeedback, candidate_slope 0 1 (by norm_num)]
  norm_num [p, feedback, marginal, projected, clampEffort, min_def, max_def]

example : ¬ IsClassicalHJB p (fun _ => 2) 1 (fun _ _ => 0) := by
  intro h
  have hPDE := ((h.2.2.2.2.1) 0 (by norm_num [mem_Ico]) 1 (by norm_num)).2.2.2
  have hs : stockDerivative (fun _ _ => 0) 0 = (fun _ => 0) := by
    funext x
    simp [stockDerivative]
  norm_num [p, timeDerivative, stockSecondDerivative, hs, reducedRhs, generator,
    diffusion, drift, maxHamiltonian, effortHamiltonian, marginal, projected, clampEffort,
    min_def, max_def] at hPDE

example : noiseIntegrand p 1 (fun _ (_ : Unit) => 2) 1 () = 0 ∧
    noiseIntegrand p 1 (fun _ (_ : Unit) => 2) 2 () = 6 := by
  norm_num [p, noiseIntegrand, diffusion]

example : feedbackProcess p (fun _ _ => 0) 0 1 (fun _ (_ : Unit) => 1) 0 () = 5 / 4 ∧
    feedbackProcess p (fun _ _ => 0) 0 1 (fun _ (_ : Unit) => 1) 1 () = 0 := by
  norm_num [p, feedbackProcess, valueFeedback, stockDerivative, feedback, marginal,
    projected, clampEffort, mem_Ico, min_def, max_def]

example : pathGain p 0 1 (fun _ (_ : Unit) => 1) (fun _ _ => 1) () =
    ∫ s in (0 : ℝ)..1, 3 * Real.exp (-s) := by
  norm_num [p, pathGain, profit, mul_comm]

example : pathGain p 1 2 (fun _ (_ : Unit) => 1) (fun _ _ => 1) () =
    ∫ s in (1 : ℝ)..2, 3 * Real.exp (-(s - 1)) := by
  norm_num [p, pathGain, profit, mul_comm]

example (T : ℝ≥0) : payoff p (Measure.dirac ()) T T (fun _ _ => 1) (fun _ _ => 2) = 0 :=
  payoff_terminal p _ T _ _

end DomainsTest.Biology.Ecology.StochasticHarvesting
