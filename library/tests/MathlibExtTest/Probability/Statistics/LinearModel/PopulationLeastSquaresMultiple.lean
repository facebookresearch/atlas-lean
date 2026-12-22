/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquaresMultiple
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.LinearModel

private theorem uniform_integral {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ((PMF.uniformFintype α).toMeasure)[f] = (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  rw [PMF.integral_eq_sum, Finset.mul_sum]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

private noncomputable abbrev μ : Measure (Bool × Bool) :=
  (PMF.uniformFintype (Bool × Bool)).toMeasure

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def s₁ (x : Bool × Bool) : ℝ := sign x.1
private def s₂ (x : Bool × Bool) : ℝ := sign x.2

/-! ### Two uncorrelated predictors: unique slopes -/

-- `Y = 3 + 2 * s₁ - s₂` with independent fair signs `s₁` and `s₂`: the unique least-squares fit
-- has intercept `3` and slopes `(2, -1)`.
example (a : ℝ) (b : Fin 2 → ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (3 + 2 * s₁ x - s₂ x - p.1 - ∑ i, p.2 i * ![s₁, s₂] i x) ^ 2 ∂μ) Set.univ (a, b) ↔
      b = ![2, -1] ∧ a = 3 := by
  have hpos : ∀ d : Fin 2 → ℝ, d ≠ 0 → 0 < Var[fun x ↦ ∑ i, d i * ![s₁, s₂] i x; μ] := by
    intro d hd
    rw [variance_eq_sub MemLp.of_discrete]
    simp only [Pi.pow_apply, uniform_integral, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_two]
    norm_num [s₁, s₂, sign]
    by_cases h0 : d 0 = 0
    · have h1 : d 1 ≠ 0 := fun h1 ↦ hd (funext fun i ↦ by fin_cases i <;> simp [h0, h1])
      nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (d 0)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (d 1)]
  rw [isMinOn_population_least_squares_multiple_iff_of_posDef (β := ![2, -1])
    MemLp.of_discrete (fun _ ↦ MemLp.of_discrete) ?_
    ((posDef_covariance_matrix_iff fun _ ↦ MemLp.of_discrete).mpr hpos)]
  · simp [uniform_integral, Fintype.sum_prod_type, s₁, s₂, sign]
    norm_num
  · intro i
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    fin_cases i <;>
      simp [uniform_integral, Fintype.sum_prod_type, Fin.sum_univ_two, s₁, s₂, sign] <;> norm_num

/-! ### Two copies of one predictor: the slopes are not identified

Without a positive definite covariance matrix the minimizer need not be unique. With the
predictors `(s₁, s₁)` and `Y = 1 + 2 * s₁`, every pair of slopes with sum `2` is a minimizer. -/

example : ¬ (Matrix.of fun i j ↦ cov[![s₁, s₁] i, ![s₁, s₁] j; μ]).PosDef := by
  rw [posDef_covariance_matrix_iff fun _ ↦ MemLp.of_discrete]
  intro h
  have h0 : Var[fun _ : Bool × Bool ↦ (0 : ℝ); μ] = 0 := variance_zero μ
  have := h ![1, -1] (fun h ↦ by simpa using congrFun h 0)
  simp [Fin.sum_univ_two, h0] at this

example (c : ℝ) :
    IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦
        ∫ x, (1 + 2 * s₁ x - p.1 - ∑ i, p.2 i * ![s₁, s₁] i x) ^ 2 ∂μ) Set.univ
      (1, ![c, 2 - c]) := by
  rw [isMinOn_population_least_squares_multiple_iff (β := ![2, 0]) MemLp.of_discrete
    (fun _ ↦ MemLp.of_discrete) ?_]
  · constructor
    · have h0 : Var[fun _ : Bool × Bool ↦ (0 : ℝ); μ] = 0 := variance_zero μ
      simpa [Fin.sum_univ_two, ← add_mul] using h0
    · simp [uniform_integral, Fintype.sum_prod_type, Fin.sum_univ_two, s₁, sign]
      norm_num
  · intro i
    rw [covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    fin_cases i <;> simp [uniform_integral, Fintype.sum_prod_type, Fin.sum_univ_two, s₁, sign]
