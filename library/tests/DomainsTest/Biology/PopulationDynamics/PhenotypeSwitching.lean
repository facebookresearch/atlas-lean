/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PhenotypeSwitching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for a switching population with unequal exit rates -/

open Matrix ProbabilityTheory
open Domains.Biology.PopulationDynamics.PhenotypeSwitching
open Domains.Biology.CancerGenomics.PhenotypicProportions (proportions)
open scoped NNReal ENNReal

noncomputable section

private def rates : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 2; 1, -1]

private theorem rates_ok : IsRateMatrix rates := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [rates] at *
  · intro i
    fin_cases i <;> norm_num [rates, Fin.sum_univ_two]

private theorem connected (i j : Fin 2) :
    Relation.ReflTransGen (fun a b => 0 < rates a b) i j := by
  by_cases h : i = j
  · subst j
    exact .refl
  · apply Relation.ReflTransGen.single
    fin_cases i <;> fin_cases j <;> norm_num [rates] at *

-- At equal sizes the first type loses one unit to switching but gains one from growth.
private theorem balanced (ω : ℕ → (Fin 2 → Fin 2) × ℝ) :
    IsPopulationPath rates rates (fun _ => ![1, -1]) 0 ω (fun _ => ![1, 1]) := by
  refine ⟨rates_ok, rates_ok, connected, connected, continuousOn_const, ?_, ?_, ?_⟩
  · intro t _ i
    fin_cases i <;> norm_num
  · intro t _
    norm_num [Fin.sum_univ_two]
  · intro t n _ _ i
    fin_cases i <;> norm_num [rates, vecMul, dotProduct, Fin.sum_univ_two] <;>
      exact hasDerivAt_const _ _

example : ∑ i, (![3, 0] ᵥ* rates) i = 0 := sum_switching_eq_zero rates_ok _

variable (ω : ℕ → (Fin 2 → Fin 2) × ℝ) {t : ℝ≥0} {n : ℕ}
  (hl : ctmcJumpTime rates 0 ω n < t) (hr : (t : ℝ≥0∞) < ctmcJumpTime rates 0 ω (n + 1))

include hl hr in
example : HasDerivAt (fun _ : ℝ => Real.log 2) 0 (t : ℝ) := by
  have hd := (balanced ω).hasDerivAt_log_total hl hr
  norm_num [proportions, dotProduct, Fin.sum_univ_two] at hd
  exact hd

include hl hr in
example : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 (t : ℝ) := by
  have hd := (balanced ω).hasDerivAt_first_fraction hl hr
  norm_num [rates, proportions, Fin.sum_univ_two] at hd
  exact hd

example (T : ℝ) : varianceRate rates_ok (fun _ _ => ![1, 1]) T = 0 := by
  have he : (fun _ : ℕ → (Fin 2 → Fin 2) × ℝ =>
      Real.log ((∑ i, (![1, 1] : Fin 2 → ℝ) i) / ∑ i, (![1, 1] : Fin 2 → ℝ) i)) = 0 := by
    ext
    norm_num [Fin.sum_univ_two]
  rw [varianceRate, he, variance_zero, zero_div]
