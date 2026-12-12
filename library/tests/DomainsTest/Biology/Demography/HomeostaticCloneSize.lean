/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.HomeostaticCloneSize.GIA
import Domains.Biology.Demography.HomeostaticCloneSize.GPA
import Domains.Biology.Demography.HomeostaticCloneSize.Homeostasis
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for clone-size models and survival normalization -/

open Domains.Biology.Demography.HomeostaticCloneSize Finset MeasureTheory Set
open MathlibExt.Probability.LinearBirthDeath

private noncomputable def gpa : TwoType := ⟨4, 1, 3, 1 / 4, 1 / 8, 1 / 2⟩

-- The mixed split is stored as (0,1), but it contributes to both daughter marginals.
example : daughter gpa.toRates 0 0 = 9 / 16 ∧ daughter gpa.toRates 0 1 = 7 / 16 := by
  norm_num [daughter, gpa, TwoType.toRates, Fin.sum_univ_two]

-- Rows receive cells from the mother in each column. Direct switching contributes to inflow.
example : meanMatrix gpa.toRates 0 0 = 0 ∧ meanMatrix gpa.toRates 0 1 = 0 ∧
    meanMatrix gpa.toRates 1 0 = 4 ∧ meanMatrix gpa.toRates 1 1 = -2 := by
  norm_num [meanMatrix, Matrix.diagonal_apply, production, daughter, removal,
    gpa, TwoType.toRates, Fin.sum_univ_two]

-- The committed compartment is reachable from the renewing compartment, but not conversely.
example : cellEdge gpa.toRates 0 1 ∧ ¬ cellEdge gpa.toRates 1 0 := by
  norm_num [cellEdge, production, daughter, gpa, TwoType.toRates, Fin.sum_univ_two]

-- Reachability in just one direction does not put the committed type in the renewing SCC.
example : (0 : Fin 2) ∈ component gpa.toRates 0 ∧ (1 : Fin 2) ∉ component gpa.toRates 0 := by
  refine ⟨⟨.refl, .refl⟩, fun h => ?_⟩
  rcases h.2.cases_head with h | ⟨k, hk, _⟩
  · exact (by decide : (1 : Fin 2) ≠ 0) h
  · fin_cases k <;>
      norm_num [cellEdge, production, daughter, gpa, TwoType.toRates, Fin.sum_univ_two] at hk

example : IsGPA gpa.toRates ({0} : Set (Fin 2)) := by
  refine ⟨0, rfl, 0, 0, ?_, Or.inl ⟨rfl, rfl⟩⟩
  norm_num [gpa, TwoType.toRates]

example : IsGIA (giaModel 2 (1 / 2)).toRates ({0} : Set (Fin 2)) := by
  intro i hi j k hp
  obtain rfl := hi
  fin_cases j <;> fin_cases k <;> norm_num [giaModel, TwoType.toRates] at hp
  norm_num

-- Birth and loss of renewing cells both have rate one per cell in this balanced fixture.
example : pgfField gpa.toRates ![(1 / 2 : ℝ), 1] 0 = 1 / 4 ∧
    pgfField gpa.toRates ![(1 / 2 : ℝ), 1] 1 = 0 := by
  norm_num [pgfField, gpa, TwoType.toRates, Fin.sum_univ_two]

-- Boundary and first internal equation of the committed master equation.
example : giaForward 5 2 (fun n => (n : ℝ) + 1) 0 = -3 ∧
    giaForward 5 2 (fun n => (n : ℝ) + 1) 1 = -5 := by
  norm_num [giaForward]

-- With p=q=1/2 the committed law is geometric with one half its mass at zero.
example : (giaLaw (1 / 2) (1 / 2)).real {0} = 1 / 2 := by
  rw [giaLaw_mass (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_one, Real.Gamma_one]

-- Count one has mass 1/4, but the interpolation multiplies it by the mean, which is 2.
example : giaMean 1 (1 / 2) = 2 ∧ (giaLaw 1 (1 / 2)).real {1} = 1 / 4 ∧
    giaInterpolation 1 (1 / 2) (1 / 2) = 1 / 2 := by
  have hMean : giaMean 1 (1 / 2) = 2 := by norm_num [giaMean]
  have hΓ₂ : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one,
      one_mul]
  have hΓ₃ : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hΓ₂, mul_one]
  have hPow : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hMass : (giaLaw 1 (1 / 2)).real {1} = 1 / 4 := by
    rw [giaLaw_mass (by norm_num) (by norm_num) (by norm_num)]
    norm_num [hΓ₂, hΓ₃, hPow]
  refine ⟨hMean, hMass, ?_⟩
  have hGrid := giaInterpolation_grid (p := 1) (q := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) 1 (by decide)
  norm_num [hMean, hMass] at hGrid
  exact hGrid

-- With Poisson mean one, both thresholds select only the empty committed compartment.
example : giaScaledCDF 1 0 0 = Real.exp (-1) ∧ giaCenteredCDF 1 0 (-1) = Real.exp (-1) := by
  have hScaled : {k : ℕ | (k : ℝ) / giaMean 1 0 ≤ 0} = {0} := by
    ext k
    simp [giaMean]
  have hCentered : {k : ℕ | Real.sqrt 1 * ((k : ℝ) / giaMean 1 0 - 1) ≤ -1} = {0} := by
    ext k
    simp [giaMean]
  simp only [giaScaledCDF, giaCenteredCDF, hScaled, hCentered, giaLaw, ite_true,
    ProbabilityTheory.poissonMeasure_real_singleton]
  norm_num

-- Finite-time survival conditioning gives a geometric positive-count law, not a density.
example : transitionProb 1 1 3 1 2 / (1 - transitionProb 1 1 3 1 0) = 3 / 16 := by
  simpa using (critical_conditional_mass 1 3 (by norm_num) (by norm_num) 1)
    |>.trans (by norm_num)

-- Half the cohort is empty. One of the two equally likely surviving clones has no
-- renewing cells, so conditioning on the renewing count would give a different law.
private noncomputable def cohort : Measure (Fin 2 → ℕ) :=
  (1 / 2 : ENNReal) • Measure.dirac (0 : Fin 2 → ℕ) +
    ((1 / 4 : ENNReal) • Measure.dirac ![1, 0] + (1 / 4 : ENNReal) • Measure.dirac ![0, 3])

private theorem totalRenewing : totalCount (![1, 0] : Fin 2 → ℕ) = 1 := by
  norm_num [totalCount, Fin.sum_univ_two]

private theorem totalCommitted : totalCount (![0, 3] : Fin 2 → ℕ) = 3 := by
  norm_num [totalCount, Fin.sum_univ_two]

private theorem totalZero : totalCount (0 : Fin 2 → ℕ) = 0 := by simp [totalCount]

private theorem cohort_integral : (∫ y, (totalCount y : ℝ) ∂cohort) = 1 := by
  have hi (y : Fin 2 → ℕ) (w : ENNReal) (hw : w ≠ ⊤) :
      Integrable (fun x => (totalCount x : ℝ)) (w • Measure.dirac y) :=
    (integrable_dirac (by finiteness)).smul_measure hw
  have h₀ := hi 0 (1 / 2) (by simp)
  have h₁ := hi ![1, 0] (1 / 4) (by simp)
  have h₂ := hi ![0, 3] (1 / 4) (by simp)
  unfold cohort
  rw [integral_add_measure h₀ (h₁.add_measure h₂), integral_add_measure h₁ h₂]
  simp only [integral_smul_measure, integral_dirac, totalZero, totalRenewing, totalCommitted]
  norm_num [ENNReal.toReal_div]

open Classical in
private theorem cohort_mass (s : Set (Fin 2 → ℕ)) (h₀ : (0 : Fin 2 → ℕ) ∉ s) :
    cohort.real s = (if (![1, 0] : Fin 2 → ℕ) ∈ s then (1 / 4 : ℝ) else 0) +
      (if (![0, 3] : Fin 2 → ℕ) ∈ s then (1 / 4 : ℝ) else 0) := by
  classical
  have hm : MeasurableSet s := .of_discrete
  unfold cohort
  simp only [measureReal_def, add_apply, smul_apply, Measure.dirac_apply' _ hm, Set.indicator,
    h₀, ite_false]
  by_cases h₁ : (![1, 0] : Fin 2 → ℕ) ∈ s <;>
    by_cases h₂ : (![0, 3] : Fin 2 → ℕ) ∈ s <;> norm_num [h₁, h₂]
  rw [ENNReal.toReal_add (by simp : (4⁻¹ : ENNReal) ≠ ⊤) (by simp : (4⁻¹ : ENNReal) ≠ ⊤)]
  norm_num

private theorem cohort_survival : cohort.real {y | 0 < totalCount y} = 1 / 2 := by
  rw [cohort_mass _ (by simp [totalZero])]
  norm_num [totalRenewing, totalCommitted]

private theorem cohort_mean : survivingMean cohort = 2 := by
  unfold survivingMean
  rw [cohort_integral, cohort_survival]
  norm_num

example : survivingMean cohort = 2 := cohort_mean

-- At x = 1 only the size-one survivor is counted; at x = 3/2 both survivors are counted.
example : survivingScaledCDF cohort 1 = 1 / 2 ∧ survivingScaledCDF cohort (3 / 2) = 1 := by
  unfold survivingScaledCDF
  simp_rw [cohort_mean, cohort_survival]
  rw [cohort_mass _ (by simp [totalZero]), cohort_mass _ (by simp [totalZero])]
  norm_num [totalRenewing, totalCommitted]
