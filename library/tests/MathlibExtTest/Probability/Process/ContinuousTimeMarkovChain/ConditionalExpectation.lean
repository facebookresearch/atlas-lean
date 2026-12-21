/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ConditionalExpectation
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel

/-! # Conditional survival for a chain with one absorbing state -/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration)

private abbrev Q : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 3; 0, 0]

private lemma rates : IsRateMatrix Q := by
  constructor
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [Q] at *
  · intro i; fin_cases i <;> norm_num [Q, Fin.sum_univ_two]

-- From state 0 the only jump goes to state 1 at rate 3; from state 1 there is no return.
example (μ : PMF (Fin 2)) {s t : ℝ≥0} (hst : s ≤ t) :
    let M := ctmcPathMeasure rates (fun i ↦ (μ i).toReal)
    let ℱ := naturalFiltration (fun u (x : ℝ≥0 → Fin 2) ↦ x u) measurable_pi_apply
    M[fun x ↦ if x t = 0 then (1 : ℝ) else 0 | ℱ s] =ᵐ[M]
      fun x ↦ if x s = 0 then Real.exp (-(3 * ((t - s : ℝ≥0) : ℝ))) else 0 := by
  intro M ℱ
  have h := rates.condExp_ctmcPathMeasure μ (Pi.single 0 1) hst
  have hp := ctmcTransition_twoStateRate (l₀ := 3) (l₁ := 0) (by norm_num) (t - s : ℝ≥0)
  simp only [neg_zero, add_zero] at hp
  simp only [mulVec_single_one, Q, hp, col_apply, stickyKernel_apply, Pi.single_apply,
    Matrix.cons_val_zero, zero_div, mul_zero, add_zero, mul_ite, mul_one] at h
  exact h

-- With no time elapsed, the whole signed payoff is already observable.
example (μ : PMF (Fin 2)) (s : ℝ≥0) (f : Fin 2 → ℝ) :
    let M := ctmcPathMeasure rates (fun i ↦ (μ i).toReal)
    let ℱ := naturalFiltration (fun u (x : ℝ≥0 → Fin 2) ↦ x u) measurable_pi_apply
    M[fun x ↦ f (x s) | ℱ s] =ᵐ[M] fun x ↦ f (x s) := by
  simpa only [tsub_self, NNReal.coe_zero, ctmcTransition_zero, one_mulVec] using
    rates.condExp_ctmcPathMeasure μ f (le_refl s)
