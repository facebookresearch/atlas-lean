/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.AssociationTests.MultiContextPredictor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the full multi-context predictor -/

open Domains.Biology.StatisticalGenetics.MultiContextPredictor
open Domains.Biology.StatisticalGenetics.MultiXcan (interceptDesign)
open MathlibExt.Probability.Statistics.ElasticNet
open Cslib.MachineLearning.LeastSquares
open WantedExt.Biology.MultiContextExpressionWanted
open Finset Matrix

namespace MultiContextPredictorTest

-- A negative specific slope reverses the net SNP effect. The three intercepts give 14.
example :
    let b : Fit 1 := (2, ![3])
    let g : Fit 1 := (-1, ![4])
    let w : Fin 3 → ℝ := ![7, 2, -3]
    (combine b g w).1 = 14 ∧ (combine b g w).2 0 = -6 ∧
      linearScore (combine b g w) ![2] = 2 ∧ (combine b g w).2 ⬝ᵥ ![5] = -30 := by
  intro b g w
  obtain ⟨h, hz⟩ := full_formula b g w ![2] ![5]
  rw [h, hz]
  norm_num [combine, linearScore, b, g, w, dotProduct]

-- Identical component scores give a singular design. There is still a minimizing fit.
example (b : Fit 1) (G : Matrix (Fin 2) (Fin 1) ℝ) (y : Fin 2 → ℝ) :
    ∃ w, ∀ v, ∑ i, (y i - linearScore (combine b b w) (G i)) ^ 2 ≤ rss (design G b b) y v := by
  obtain ⟨w, hw⟩ := (recombination G b b y).1
  refine ⟨w, fun v ↦ ?_⟩
  simpa only [rss_eq_sum, fitted_values] using hw v

private noncomputable def tuning : Tuning 2 where
  folds := {{0}, {1}}
  partition := by
    intro i
    refine ⟨{i}, ?_, ?_⟩
    · fin_cases i <;> simp
    · rintro H ⟨hH, hi⟩
      simp only [mem_insert, mem_singleton] at hH
      rcases hH with rfl | rfl <;> rw [mem_singleton.mp hi]
  valid := by decide
  grid := {(1, 1 / 2)}
  candidates := singleton_nonempty _
  bounds := by norm_num [Set.mem_Icc]

-- Two standardized columns of opposite sign have zero shared target. The folds each hold
-- out one row, and no rank assumption is needed even with a constant genotype column.
example :
    let E := fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else -1
    let G : Matrix (Fin 2) (Fin 1) ℝ := 0
    ∃ b g w, Trained G E tuning (fun _ ↦ tuning) b g w ∧
      (fun p : Fin 2 × Fin 2 ↦ shared E p.1) ⬝ᵥ specific E = 0 := by
  intro E G
  have reg : ∀ p ∈ tuning.grid, 0 < p.1 ∧ p.2 < 1 := by norm_num [tuning]
  obtain ⟨b, g, w, h⟩ := exists_trained G (by decide) E tuning (fun _ ↦ tuning) reg (fun _ ↦ reg)
  refine ⟨b, g, w, h, (trained_predictor G E ?_ ?_ h).1⟩
  · intro j
    fin_cases j <;> norm_num [E, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [E, Fin.sum_univ_two]

-- The intercept-only fit has RSS 8 and the single-predictor fit has RSS 4.
example :
    let X : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 1, 0; 1, 1; 1, 1]
    let y : Fin 4 → ℝ := ![0, 2, 2, 4]
    ∃ l₀ l₁, IsGreatest (logValues interceptDesign y) l₀ ∧ IsGreatest (logValues X y) l₁ ∧
      l₁ - l₀ = 4 * Real.log 2 := by
  intro X y
  let a : Unit → ℝ := fun _ ↦ 2
  let b : Fin 2 → ℝ := ![1, 2]
  have ha : a ∈ rssMinimizers interceptDesign y := by
    apply (rss_le_iff_normal _ _ _).mpr
    funext i
    norm_num [interceptDesign, a, y, mulVec, dotProduct, Fin.sum_univ_four]
  have hb : b ∈ rssMinimizers X y := by
    apply (rss_le_iff_normal _ _ _).mpr
    funext i
    fin_cases i <;> norm_num [X, b, y, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  have h₀ : rss interceptDesign y a = 8 := by
    norm_num [rss_eq_sum, interceptDesign, a, y, mulVec, dotProduct, Fin.sum_univ_four]
  have h₁ : rss X y b = 4 := by
    norm_num [rss_eq_sum, X, b, y, mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  obtain ⟨l₀, l₁, h, h', eq⟩ := likelihood_ratio (by decide) ha hb
    (by rw [h₀]; norm_num) (by rw [h₁]; norm_num)
  exact ⟨l₀, l₁, h, h', by norm_num [h₀, h₁] at eq; exact eq⟩

-- The specific test uses deviations and one predictor. The full test uses the original
-- column and both predictors with the two-degree-of-freedom cutoff.
example {n m c : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) (E : Fin n × Fin c → ℝ)
    (b : Fit m) (g : Fin c → Fit m) (q : ℕ → ℝ) (j : Fin c) :
    let decisions := heritability G E b g q
    (decisions.2.1 j ↔ passes q 1 (Matrix.of fun i ↦ ![1, linearScore (g j) (G i)])
      (fun i ↦ specific E (i, j))) ∧
    (decisions.2.2 j ↔ passes q 2 (design G b (g j)) (fun i ↦ E (i, j))) := ⟨Iff.rfl, Iff.rfl⟩

end MultiContextPredictorTest
