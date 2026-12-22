/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVariance
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NormNum

/-!
# Examples of the analytic mean and variance

* The generating function of a fair coin, `f(z) = (1 + z) / 2`, has analytic mean `1 / 2` and
  analytic variance `1 / 4`, the mean and variance of the Bernoulli law with parameter `1 / 2`;
  by `deriv_log_comp_exp_div`, `1 / 4` is also the second derivative at `0` of
  `s ↦ log ((1 + e^s) / 2)`.
* The unnormalized `f(z) = 1 + z`, with `f(1) = 2`, has the same analytic mean and variance:
  both definitions divide by `f(1)`.
* For the constant random variable `X = 2` (a Dirac law), `analyticMean_analyticVariance_pgf`
  gives analytic mean `E[X] = 2` and analytic variance `Var(X) = 0` for its generating function.
-/

namespace MetaMathlibExt

open Complex MeasureTheory ProbabilityTheory

private theorem deriv_coin : deriv (fun z : ℂ => (1 + z) / 2) = fun _ => 1 / 2 := by
  funext z
  have h : HasDerivAt (fun z : ℂ => (1 + z) / 2) ((0 + 1) / 2) z :=
    ((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)).div_const 2
  rw [h.deriv]
  norm_num

example : analyticMean (fun z : ℂ => (1 + z) / 2) = 1 / 2 := by
  simp only [analyticMean, deriv_coin]
  norm_num

example : analyticVariance (fun z : ℂ => (1 + z) / 2) = 1 / 4 := by
  simp only [analyticVariance, deriv_coin, deriv_const]
  norm_num

example : deriv (deriv fun s => log ((1 + exp s) / 2)) 0 = 1 / 4 := by
  have h := (deriv_log_comp_exp_div (f := fun z : ℂ => (1 + z) / 2) (by fun_prop)
    (by norm_num)).2
  have h1 : ((1 : ℂ) + 1) / 2 = 1 := by norm_num
  simp only [h1, div_one] at h
  rw [h]
  simp only [analyticVariance, deriv_coin, deriv_const]
  norm_num

private theorem deriv_onePlus : deriv (fun z : ℂ => 1 + z) = fun _ => 1 := by
  funext z
  have h : HasDerivAt (fun z : ℂ => 1 + z) (0 + 1) z :=
    (hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_id z)
  rw [h.deriv]
  norm_num

example : analyticMean (fun z : ℂ => 1 + z) = 1 / 2 := by
  simp only [analyticMean, deriv_onePlus]
  norm_num

example : analyticVariance (fun z : ℂ => 1 + z) = 1 / 4 := by
  simp only [analyticVariance, deriv_onePlus, deriv_const]
  norm_num

example :
    analyticMean (fun z : ℂ => ∑' n, ((Measure.dirac () : Measure Unit).real
      ((fun _ : Unit => 2) ⁻¹' {n}) : ℂ) * z ^ n) = 2 ∧
    analyticVariance (fun z : ℂ => ∑' n, ((Measure.dirac () : Measure Unit).real
      ((fun _ : Unit => 2) ⁻¹' {n}) : ℂ) * z ^ n) = 0 := by
  have hs : Summable fun n : ℕ =>
      (Measure.dirac () : Measure Unit).real ((fun _ : Unit => 2) ⁻¹' {n}) * 2 ^ n := by
    apply summable_of_ne_finset_zero (s := {2})
    intro n hn
    have h2 : (2 : ℕ) ≠ n := fun h => hn (by simp [← h])
    simp [h2]
  obtain ⟨-, -, hm, hv⟩ := analyticMean_analyticVariance_pgf (μ := Measure.dirac ())
    (X := fun _ : Unit => 2) measurable_const (by norm_num : (1 : ℝ) < 2) hs
  refine ⟨?_, ?_⟩
  · rw [hm]
    simp
  · rw [hv]
    simp [variance_dirac]

end MetaMathlibExt
